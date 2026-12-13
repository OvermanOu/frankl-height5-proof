"""Create or update a Zenodo Draft deposit, pre-reserve an official DOI, and upload the replication archive.

Usage:
    python tools/zenodo_deposit_draft.py --zip ../../dist/frankl-height5-proof-zenodo-v1.0.0.zip
    # or update an existing unpublished draft deposit:
    python tools/zenodo_deposit_draft.py --deposit-id 12345678 --zip ../../dist/frankl-height5-proof-zenodo-v1.0.0.zip

Reads `ZENODO_TOKEN` / `ZENODO_ACCESS_TOKEN` from the process environment or `~/.env`
unless `--token` is passed explicitly. Never prints or logs the token.

By default, this script leaves the deposit as an UNPUBLISHED DRAFT so the author can
inspect the pre-reserved DOI, stamp it into the final LaTeX/CITATION.cff if desired,
and publish manually in Zenodo (or pass `--publish`).
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import urllib.error
import urllib.request
from pathlib import Path

PKG_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_META = PKG_ROOT / ".zenodo.json"


def _load_token_from_home_env() -> str | None:
    """Safely read ZENODO_TOKEN / ZENODO_ACCESS_TOKEN from ~/.env without logging it."""
    env_path = Path.home() / ".env"
    if not env_path.is_file():
        return None
    for line in env_path.read_text(encoding="utf-8-sig").splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#") or "=" not in stripped:
            continue
        key, val = stripped.split("=", 1)
        if key.strip() in {"ZENODO_TOKEN", "ZENODO_ACCESS_TOKEN"}:
            cleaned = val.strip().strip('"').strip("'")
            if cleaned:
                return cleaned
    return None


def _api_request(
    url: str,
    token: str,
    *,
    method: str = "GET",
    json_body: dict | None = None,
    raw_bytes: bytes | None = None,
) -> dict:
    headers = {
        "Authorization": f"Bearer {token}",
        "User-Agent": "frankl-height5-zenodo-uploader/1.0",
    }
    data: bytes | None = None
    if json_body is not None:
        data = json.dumps(json_body).encode("utf-8")
        headers["Content-Type"] = "application/json"
    elif raw_bytes is not None:
        data = raw_bytes
        headers["Content-Type"] = "application/octet-stream"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=120) as resp:
            body = resp.read().decode("utf-8")
            return json.loads(body) if body.strip() else {}
    except urllib.error.HTTPError as exc:
        err_text = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"Zenodo HTTP {exc.code} on {method} {url}: {err_text}") from exc


def main() -> None:
    default_token = (
        os.environ.get("ZENODO_TOKEN")
        or os.environ.get("ZENODO_ACCESS_TOKEN")
        or _load_token_from_home_env()
    )
    parser = argparse.ArgumentParser(description="Upload replication archive to Zenodo and pre-reserve a DOI.")
    parser.add_argument("--token", default=default_token, help="Zenodo Personal Access Token")
    parser.add_argument("--deposit-id", type=int, default=0, help="Optional existing unpublished draft deposit ID to update")
    parser.add_argument("--force-deposit", action="store_true", help="Bypass title guard when updating --deposit-id")
    parser.add_argument("--zip", default="", help="Path to archive ZIP (e.g., dist/frankl-height5-proof-zenodo-v1.0.0.zip)")
    parser.add_argument("--metadata", default=str(DEFAULT_META), help="Path to .zenodo.json metadata file")
    parser.add_argument("--sandbox", action="store_true", help="Target sandbox.zenodo.org instead of production zenodo.org")
    parser.add_argument("--publish", action="store_true", help="Publish immediately (DANGEROUS: mints immutable DOI; default is Draft)")
    args = parser.parse_args()

    if not args.token:
        print("ERROR: Provide a Zenodo API token via --token, $env:ZENODO_TOKEN, or ~/.env.", file=sys.stderr)
        sys.exit(2)

    base_url = "https://sandbox.zenodo.org" if args.sandbox else "https://zenodo.org"
    meta_payload = json.loads(Path(args.metadata).read_text(encoding="utf-8"))
    meta_payload["prereserve_doi"] = True

    dep_init: dict = {}
    if args.deposit_id > 0:
        dep_cur = _api_request(f"{base_url}/api/deposit/depositions/{args.deposit_id}", args.token, method="GET")
        if dep_cur.get("submitted"):
            raise RuntimeError(f"Deposit {args.deposit_id} is already published/submitted; refusing to modify.")
        existing_title = (dep_cur.get("title") or dep_cur.get("metadata", {}).get("title") or "").strip()
        if existing_title and "Frankl" not in existing_title and not args.force_deposit:
            raise RuntimeError(f"Refusing to modify unrelated deposit {args.deposit_id} ({existing_title!r}).")
        dep = _api_request(
            f"{base_url}/api/deposit/depositions/{args.deposit_id}",
            args.token,
            method="PUT",
            json_body={"metadata": meta_payload},
        )
        dep_id = dep["id"]
        print(f"UPDATED DRAFT DEPOSIT: id={dep_id}")
    else:
        dep_init = _api_request(f"{base_url}/api/deposit/depositions", args.token, method="POST", json_body={})
        dep_id = dep_init["id"]
        dep = _api_request(
            f"{base_url}/api/deposit/depositions/{dep_id}",
            args.token,
            method="PUT",
            json_body={"metadata": meta_payload},
        )
        print(f"CREATED DRAFT DEPOSIT: id={dep_id}")

    prereserved_doi = (
        dep.get("metadata", {}).get("prereserve_doi", {}).get("doi")
        or dep_init.get("metadata", {}).get("prereserve_doi", {}).get("doi")
        or ""
    )
    bucket_url = dep.get("links", {}).get("bucket") or dep_init.get("links", {}).get("bucket") or ""
    print(f"PRE-RESERVED DOI: {prereserved_doi}")
    print(f"DEPOSIT WEB URL:  {base_url}/deposit/{dep_id}")

    if args.zip:
        zip_path = Path(args.zip)
        assert zip_path.is_file(), f"Archive not found: {zip_path}"
        upload_url = f"{bucket_url}/{zip_path.name}"
        _api_request(upload_url, args.token, method="PUT", raw_bytes=zip_path.read_bytes())
        print(f"UPLOADED ARCHIVE: {zip_path.name} ({zip_path.stat().st_size} bytes)")

    pdf_path = PKG_ROOT / "paper" / "Frankl_Union_Closed_Height_Five.pdf"
    if pdf_path.is_file():
        _api_request(f"{bucket_url}/{pdf_path.name}", args.token, method="PUT", raw_bytes=pdf_path.read_bytes())
        print(f"UPLOADED PDF:     {pdf_path.name} ({pdf_path.stat().st_size} bytes)")

    if args.publish:
        pub = _api_request(dep["links"]["publish"], args.token, method="POST")
        print(f"PUBLISHED RECORD: {pub.get('links', {}).get('record_html', '')}")
    else:
        print("STATUS: Saved safely as an UNPUBLISHED DRAFT. Review on Zenodo before publishing.")


if __name__ == "__main__":
    main()
