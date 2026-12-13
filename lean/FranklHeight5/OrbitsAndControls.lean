import FranklHeight5.Basic

/- Kernel-verified Proposition 6.1 (2K_2-free two-orbit classification on K_4)
   and all 7 distinct structural witness families (fam_rho1, fam_rho2, w_k3,
   w_star, w_tri, w_star_c2, w_star_c2_relabeled) checked by `by decide`. -/

namespace FranklHeight5

def k4EdgePairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

-- Disjoint edge-index pairs in k4EdgePairs: {(0,5), (1,4), (2,3)}
def is2K2Free (g : Nat) : Bool :=
  !(g.testBit 0 && g.testBit 5) &&
  !(g.testBit 1 && g.testBit 4) &&
  !(g.testBit 2 && g.testBit 3)

-- K4_Star: center 0 incident to 1,2,3 -> edges (0,1)=0, (0,2)=1, (0,3)=2 => mask 7
def k4StarMask : Nat := 7

-- K4_Triangle: triangle on {0,1,2} -> edges (0,1)=0, (0,2)=1, (1,2)=3 => mask 11
def k4TriMask : Nat := 11

def perms4 : List (List Nat) :=
  [ [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
    [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
    [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
    [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0] ]

def edgeIndex (u v : Nat) : Nat :=
  let a := if u < v then u else v
  let b := if u < v then v else u
  match a, b with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5

def permuteGraph (p : List Nat) (g : Nat) : Nat :=
  (List.range 6).foldl (fun acc e =>
    if g.testBit e then
      let (u, v) := match e with
        | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)
      acc ||| (1 <<< edgeIndex (p.getD u 0) (p.getD v 0))
    else acc) 0

def embedsIntoOrbits (g : Nat) : Bool :=
  perms4.any (fun p =>
    let pg := permuteGraph p g
    subsetMask pg k4StarMask || subsetMask pg k4TriMask)

def checkTwoOrbitClassification : Bool :=
  let all64 := List.range 64
  let free := all64.filter is2K2Free
  (free.length == 27) && free.all embedsIntoOrbits

theorem prop_two_orbit_classification : checkTwoOrbitClassification = true := by
  decide

/- Fast executable verifier for finite union-closed witness families -/

def popcountBits (width m : Nat) : Nat :=
  match width with
  | 0 => 0
  | w + 1 => (if m.testBit w then 1 else 0) + popcountBits w m

def addGen (acc : List Nat) (g : Nat) : List Nat :=
  let news := g :: acc.map (fun a => a ||| g)
  news.foldl (fun s x => if s.elem x then s else x :: s) acc

def unionClosure (gens : List Nat) : List Nat :=
  gens.foldl addGen []

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | h :: t => if x < h then x :: h :: t else if x == h then h :: t else h :: insertSorted x t

def sortAsc (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSorted x acc) []

def posetHeight (fam : List Nat) : Nat :=
  let sorted := sortAsc fam
  let dp := sorted.foldl (fun (acc : List (Nat × Nat)) m =>
    let best := acc.foldl (fun mx (sub, h) =>
      if sub != m && subsetMask sub m && mx < h then h else mx) 0
    (m, best + 1) :: acc) []
  dp.foldl (fun mx (_, h) => if mx < h then h else mx) 0

def dedupNats (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if acc.elem x then acc else x :: acc) []

def joinIrreducibles (fam : List Nat) : List Nat :=
  fam.filter (fun j =>
    let below := fam.filter (fun a => strictSubsetMask a j)
    !below.any (fun a => below.any (fun b => (a ||| b) == j)))

def minCoverAux (traces : List Nat) (cov target stepsLeft : Nat) : Bool :=
  if cov == target then true
  else if stepsLeft == 0 then false
  else match traces with
  | [] => false
  | t :: rest =>
    let cov' := cov ||| t
    (cov' != cov && minCoverAux rest cov' target (stepsLeft - 1)) ||
    minCoverAux rest cov target stepsLeft

def exactRhoC (fam : List Nat) (km : Nat) : Nat :=
  let jis := joinIrreducibles fam
  let raw := dedupNats ((jis.map (fun j => j &&& km)).filter (fun t => t != 0))
  let maxTraces := raw.filter (fun t => !raw.any (fun s => strictSubsetMask t s))
  ((List.range (maxTraces.length + 2)).drop 1).find? (fun k => minCoverAux maxTraces 0 km k) |>.getD 0

def sigmaTopFiber (fam : List Nat) (n sCrit : Nat) : Nat :=
  let km := (1 <<< sCrit) - 1
  let u := (1 <<< n) - 1
  let top := fam.filter (fun a => (a &&& km) == km)
  top.foldl (fun acc a => acc + popcountBits (n - sCrit) ((u ^^^ a) >>> sCrit)) 0

def topFiberBound (r z : Nat) : Nat :=
  let b := z - 1
  if r == 0 || b <= r then 0
  else
    let m := b - r
    let sk := (m * (m + 1)) / 2
    let extra := r * (z - 1 - r)
    let bound2 := r + (if sk < extra then sk else extra)
    if bound2 < r * b then bound2 else r * b

def checkStructuralFamily (gens : List Nat) (n sCrit expectedRhoC : Nat) (checkTopSigmaViol : Bool) : Bool :=
  let fam := sortAsc (unionClosure gens)
  let u := (1 <<< n) - 1
  let km := (1 <<< sCrit) - 1
  let r := n - sCrit
  let h0 := !(fam.elem 0)
  let hh := posetHeight fam == 5
  let hmin2 := fam.all (fun m => popcountBits n m >= 2)
  let hsep := (List.range n).all (fun i =>
    ((List.range n).drop (i + 1)).all (fun j =>
      fam.filter (fun m => m.testBit i) != fam.filter (fun m => m.testBit j)))
  let hrho := exactRhoC fam km == expectedRhoC
  let htop := (List.range sCrit).all (fun a =>
    (fam.elem (u ^^^ (1 <<< a))) &&
    ((List.range sCrit).drop (a + 1)).all (fun b =>
      (fam.elem (u ^^^ (1 <<< a) ^^^ (1 <<< b))) &&
      (fam.filter (fun m => !m.testBit a && !m.testBit b)).length >= n - 1))
  let cuList := (List.range r).map (fun idx =>
    let v := sCrit + idx
    fam.foldl (fun acc m => if !m.testBit v then acc ||| m else acc) 0)
  let hcu := cuList.all (fun cu => ((cu &&& km) == km) && (fam.elem cu)) &&
    (dedupNats cuList).length == r
  let hsig := if !checkTopSigmaViol then true else
    let topCard := (fam.filter (fun a => (a &&& km) == km)).length
    sigmaTopFiber fam n sCrit > topFiberBound r topCard
  h0 && hh && hmin2 && hsep && hrho && htop && hcu && hsig

-- Witness generator lists matching standalone_height5_audit.py verbatim
def famRho1Gens : List Nat :=
  [7, 15, 31, 63, 120] ++
  ((List.range 4).map (fun u => ((15 ^^^ (1 <<< u)) <<< 3))) ++
  [126, 125, 123, 124, 122, 121]

def famRho2Gens : List Nat :=
  [3, 12, 25, 26, 49, 50, 52, 56, 120]

def wK3Gens : List Nat :=
  [127, 126, 125, 123, 124, 122, 121, 15 <<< 3, 14 <<< 3, 13 <<< 3] ++
  ([1, 2, 4].foldl (fun acc kb =>
    acc ++ (List.range 4).map (fun u => kb ||| ((15 ^^^ (1 <<< u)) <<< 3))) [])

def wStarGens : List Nat :=
  [15 <<< 4] ++
  ((List.range 4).map (fun u => 1 ||| ((15 ^^^ (1 <<< u)) <<< 4))) ++
  ([2, 4, 8].foldl (fun acc q =>
    acc ++ (List.range 2).map (fun u => q ||| ((15 ^^^ (1 <<< u)) <<< 4))) []) ++
  ([3, 5, 9].foldl (fun acc p =>
    acc ++ (List.range 4).map (fun u => p ||| ((15 ^^^ (1 <<< u)) <<< 4))) [])

def wTriGens : List Nat :=
  [15 <<< 4] ++
  ((List.range 4).map (fun u => 8 ||| ((15 ^^^ (1 <<< u)) <<< 4))) ++
  ([1, 2, 4].foldl (fun acc q =>
    acc ++ (List.range 2).map (fun u => q ||| ((15 ^^^ (1 <<< u)) <<< 4))) []) ++
  ([3, 5, 6].foldl (fun acc e =>
    acc ++ (List.range 4).map (fun u => e ||| ((15 ^^^ (1 <<< u)) <<< 4))) [])

def wStarC2Gens : List Nat :=
  [15 <<< 4] ++
  ((List.range 4).map (fun u => 2 ||| ((15 ^^^ (1 <<< u)) <<< 4))) ++
  ((List.range 3).map (fun u => 1 ||| ((15 ^^^ (1 <<< u)) <<< 4))) ++
  ((List.range 3).map (fun u => 4 ||| ((15 ^^^ (1 <<< u)) <<< 4))) ++
  [8 ||| (15 <<< 4)] ++
  ([3, 6, 10].foldl (fun acc p =>
    acc ++ (List.range 4).map (fun u => p ||| ((15 ^^^ (1 <<< u)) <<< 4))) [])

def swapBits01 (m : Nat) : Nat :=
  let b0 := m &&& 1
  let b1 := (m >>> 1) &&& 1
  (m ^^^ (m &&& 3)) ||| b1 ||| (b0 <<< 1)

def wStarC2RelabeledGens : List Nat :=
  wStarC2Gens.map swapBits01

set_option maxRecDepth 8192 in
theorem neg_control_rho1_verified :
    checkStructuralFamily famRho1Gens 7 3 1 true = true := by decide

set_option maxRecDepth 8192 in
theorem neg_control_rho2_verified :
    checkStructuralFamily famRho2Gens 7 3 2 true = true := by decide

set_option maxRecDepth 8192 in
theorem pos_control_w_k3_verified :
    checkStructuralFamily wK3Gens 7 3 3 false = true := by decide

set_option maxRecDepth 8192 in
theorem pos_control_w_star_verified :
    checkStructuralFamily wStarGens 8 4 3 false = true := by decide

set_option maxRecDepth 8192 in
theorem pos_control_w_tri_verified :
    checkStructuralFamily wTriGens 8 4 3 false = true := by decide

set_option maxRecDepth 8192 in
theorem matched_control_w_star_c2_verified :
    checkStructuralFamily wStarC2Gens 8 4 3 false = true := by decide

set_option maxRecDepth 8192 in
theorem matched_control_w_star_c2_relabeled_verified :
    checkStructuralFamily wStarC2RelabeledGens 8 4 3 false = true := by decide

end FranklHeight5
