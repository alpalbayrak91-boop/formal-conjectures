/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FormalConjecturesUtil

/-!
# Erdős Problem 103

*Reference:* [erdosproblems.com/103](https://www.erdosproblems.com/103)
-/

@[expose] public section

open Filter EuclideanGeometry

namespace Erdos103

/--
The family of finite subsets $B \subset \mathbb{R}^2$ of size $n$ in which all pairwise
distances are at least $1$, using `Metric.IsSeparated'` (`≥ 1`) rather than `IsSeparated` (`> 1`).
-/
def separatedSets (n : ℕ) : Set (Finset ℝ²) :=
  {B | B.card = n ∧ Metric.IsSeparated' 1 (B : Set ℝ²)}

/--
$A$ is a diameter-minimising configuration of $n$ points in $\mathbb{R}^2$ with minimum
pairwise distance at least $1$.
-/
def IsMinimiser (n : ℕ) (A : Finset ℝ²) : Prop :=
  A ∈ separatedSets n ∧ IsMinOn (fun B : Finset ℝ² => Metric.diam (B : Set ℝ²)) (separatedSets n) A

/--
Two finite point sets in $\mathbb{R}^2$ are congruent if some ambient Euclidean isometry
maps one onto the other.
-/
def Congruent (A B : Finset ℝ²) : Prop :=
  ∃ f : ℝ² ≃ᵢ ℝ², f '' A = B

/--
$h(n)$ is the number of incongruent $n$-point configurations in $\mathbb{R}^2$ that minimise
the diameter subject to all pairwise distances being at least $1$, defined as the supremum
in $\mathbb{N}_\infty$ of the sizes of pairwise incongruent families of minimisers.
-/
noncomputable def h (n : ℕ) : ℕ∞ :=
  ⨆ (S : Finset (Finset ℝ²))
    (_ : (∀ A ∈ S, IsMinimiser n A) ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B),
    (S.card : ℕ∞)

/--
Let $h(n)$ count the number of incongruent sets of $n$ points in $\mathbb{R}^2$ which minimize the
diameter subject to the minimal distance between points being at least $1$.

Does $h(n) \to \infty$ as $n \to \infty$?
-/
@[category research open, question, AMS 52]
theorem erdos_103 : Tendsto h atTop (nhds ⊤) := by
  sorry

/--
Erdős remarks that it is not even proved that $h(n) \ge 2$ for all sufficiently large $n$.
-/
@[category research open, question, AMS 52]
theorem erdos_103.variants.two_le : ∀ᶠ n in atTop, 2 ≤ h n := by
  sorry

/-!
## Finite Decidable $A_2$ Eisenstein Lattice Variant (`h_hex`)

Restricting point configurations to the unit-separated triangular ($A_2$ Eisenstein) lattice
$\Lambda_{A_2} = \{u e_1 + v e_2 : u, v \in \mathbb{Z}\}$ with squared Euclidean norm
$\|u e_1 + v e_2\|^2 = u^2 - u v + v^2$ (Loeschian norms, OEIS A003136) and lattice-preserving
planar isometries $D_6 \ltimes \mathbb{Z}^2$ yields a computable discrete analogue `h_hex : ℕ → ℕ`.
Every distinct pair in $\Lambda_{A_2}$ has squared Euclidean distance at least $1$, and every
$n$-point configuration ($n \ge 2$) of minimal squared diameter $D^2 \le (n - 1)^2$ maps under
$D_6 \ltimes \mathbb{Z}^2$ into the finite Reuleaux lens
$\{p \in \Lambda_{A_2} : \|p\|^2 \le D^2 \land \|p - r\|^2 \le D^2\}$ of a $D_6$-orbit
representative $r$ on the shell $\|r\|^2 = D^2$.
-/

/-- Squared Euclidean norm $u^2 - u v + v^2$ on the $A_2$ Eisenstein lattice $\mathbb{Z}^2$. -/
def loeschianNorm (p : ℤ × ℤ) : ℤ :=
  p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2

/-- Squared Euclidean distance between two $A_2$ lattice points in axial coordinates. -/
def hexDistSq (p q : ℤ × ℤ) : ℤ :=
  loeschianNorm (p.1 - q.1, p.2 - q.2)

/-- Every pair of distinct points on the $A_2$ lattice has squared distance at least $1$. -/
@[category API, AMS 52]
theorem hexDistSq_pos_of_ne {p q : ℤ × ℤ} (hne : p ≠ q) : 1 ≤ hexDistSq p q := by
  dsimp [hexDistSq, loeschianNorm]
  have hsq : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 + (p.1 - q.1 - (p.2 - q.2)) ^ 2 := by
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h => hne (Prod.ext h1 h)
      have hpos : 0 < (p.2 - q.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
      nlinarith
    · have hpos : 0 < (p.1 - q.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      nlinarith
  nlinarith

/-- Exact coordinate box bound $3 u^2 \le 4 d_2$ and $3 v^2 \le 4 d_2$ for Loeschian disks. -/
@[category API, AMS 52]
theorem loeschianNorm_coord_sq_bound {p : ℤ × ℤ} {d2 : ℤ} (h : loeschianNorm p ≤ d2) :
    3 * p.1 ^ 2 ≤ 4 * d2 ∧ 3 * p.2 ^ 2 ≤ 4 * d2 := by
  dsimp [loeschianNorm] at h
  have h1 : 4 * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2) = 3 * p.1 ^ 2 + (2 * p.2 - p.1) ^ 2 := by ring
  have h2 : 4 * (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2) = 3 * p.2 ^ 2 + (2 * p.1 - p.2) ^ 2 := by ring
  constructor <;> nlinarith

/-- Action of the $12$-element dihedral point group $D_6$ on axial $A_2$ coordinates. -/
def d6Act (k : Fin 12) (p : ℤ × ℤ) : ℤ × ℤ :=
  let (u, v) := p
  match k.val with
  | 0 => (u, v)
  | 1 => (u - v, u)
  | 2 => (-v, u - v)
  | 3 => (-u, -v)
  | 4 => (v - u, -u)
  | 5 => (v, v - u)
  | 6 => (v, u)
  | 7 => (u - v, -v)
  | 8 => (-u, v - u)
  | 9 => (-v, -u)
  | 10 => (v - u, v)
  | _ => (u, u - v)

/-- Every $D_6$ operation preserves the Loeschian quadratic form on $\mathbb{Z}^2$. -/
@[category API, AMS 52]
theorem loeschianNorm_d6Act (k : Fin 12) (p : ℤ × ℤ) :
    loeschianNorm (d6Act k p) = loeschianNorm p := by
  fin_cases k <;> simp [d6Act, loeschianNorm] <;> ring

/-- Kernel-friendly `ℕ`-primitive Loeschian squared distance on shifted coordinates `(i, j)`. -/
def natHexDistSq (p q : ℕ × ℕ) : ℕ :=
  if Nat.ble q.1 p.1 then
    let du := Nat.sub p.1 q.1
    if Nat.ble q.2 p.2 then
      let dv := Nat.sub p.2 q.2
      Nat.sub (Nat.add (Nat.mul du du) (Nat.mul dv dv)) (Nat.mul du dv)
    else
      let dv := Nat.sub q.2 p.2
      Nat.add (Nat.add (Nat.mul du du) (Nat.mul dv dv)) (Nat.mul du dv)
  else
    let du := Nat.sub q.1 p.1
    if Nat.ble p.2 q.2 then
      let dv := Nat.sub q.2 p.2
      Nat.sub (Nat.add (Nat.mul du du) (Nat.mul dv dv)) (Nat.mul du dv)
    else
      let dv := Nat.sub p.2 q.2
      Nat.add (Nat.add (Nat.mul du du) (Nat.mul dv dv)) (Nat.mul du dv)

/-- `natHexDistSq` coincides with `hexDistSq` on any shifted box `(i - r, j - r)`. -/
@[category API, AMS 52]
theorem natHexDistSq_eq_hexDistSq (p q : ℕ × ℕ) (r : ℤ) :
    (natHexDistSq p q : ℤ) = hexDistSq ((p.1 : ℤ) - r, (p.2 : ℤ) - r)
      ((q.1 : ℤ) - r, (q.2 : ℤ) - r) := by
  unfold natHexDistSq hexDistSq loeschianNorm
  by_cases hu : q.1 ≤ p.1
  · by_cases hv : q.2 ≤ p.2
    · simp only [Nat.ble_eq, hu, hv, ↓reduceIte]
      change (((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) -
        (p.1 - q.1) * (p.2 - q.2) : ℕ) : ℤ) = _
      have hge : (p.1 - q.1) * (p.2 - q.2) ≤
          (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) := by nlinarith
      rw [Int.ofNat_sub hge]
      push_cast [Int.ofNat_sub hu, Int.ofNat_sub hv]
      ring
    · have hv' : p.2 ≤ q.2 := Nat.le_of_not_le hv
      simp only [Nat.ble_eq, hu, hv, ↓reduceIte]
      change (((p.1 - q.1) * (p.1 - q.1) + (q.2 - p.2) * (q.2 - p.2) +
        (p.1 - q.1) * (q.2 - p.2) : ℕ) : ℤ) = _
      push_cast [Int.ofNat_sub hu, Int.ofNat_sub hv']
      ring
  · have hu' : p.1 ≤ q.1 := Nat.le_of_not_le hu
    by_cases hv : p.2 ≤ q.2
    · simp only [Nat.ble_eq, hu, hv, ↓reduceIte]
      change (((q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) -
        (q.1 - p.1) * (q.2 - p.2) : ℕ) : ℤ) = _
      have hge : (q.1 - p.1) * (q.2 - p.2) ≤
          (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) := by nlinarith
      rw [Int.ofNat_sub hge]
      push_cast [Int.ofNat_sub hu', Int.ofNat_sub hv]
      ring
    · have hv' : q.2 ≤ p.2 := Nat.le_of_not_le hv
      simp only [Nat.ble_eq, hu, hv, ↓reduceIte]
      change (((q.1 - p.1) * (q.1 - p.1) + (p.2 - q.2) * (p.2 - q.2) +
        (q.1 - p.1) * (p.2 - q.2) : ℕ) : ℤ) = _
      push_cast [Int.ofNat_sub hu', Int.ofNat_sub hv']
      ring

/-- Nonnegative shifted $D_6$ action on `[0, 2r]^2` with offset `off = 2 * r`. -/
def d6ActShifted (off k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let i := p.1
  let j := p.2
  match k with
  | 0 => (Nat.add off i, Nat.add off j)
  | 1 => (Nat.sub (Nat.add off i) j, Nat.add off i)
  | 2 => (Nat.sub off j, Nat.sub (Nat.add off i) j)
  | 3 => (Nat.sub off i, Nat.sub off j)
  | 4 => (Nat.sub (Nat.add off j) i, Nat.sub off i)
  | 5 => (Nat.add off j, Nat.sub (Nat.add off j) i)
  | 6 => (Nat.add off j, Nat.add off i)
  | 7 => (Nat.sub (Nat.add off i) j, Nat.sub off j)
  | 8 => (Nat.sub off i, Nat.sub (Nat.add off j) i)
  | 9 => (Nat.sub off j, Nat.sub off i)
  | 10 => (Nat.sub (Nat.add off j) i, Nat.add off j)
  | _ => (Nat.add off i, Nat.sub (Nat.add off i) j)

/-- Minimum of two natural numbers via `Nat.ble`. -/
def natMinFast (a b : ℕ) : ℕ :=
  if Nat.ble a b then a else b

/-- Fast Boolean equality on `ℕ × ℕ`. -/
def ptEqFast (p q : ℕ × ℕ) : Bool :=
  Nat.beq p.1 q.1 && Nat.beq p.2 q.2

/-- Fast lexicographic comparison on `ℕ × ℕ`. -/
def ptLeFast (p q : ℕ × ℕ) : Bool :=
  if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1

/-- First-coordinate minimum over a shifted point list. -/
def minCoord1 (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => m
  | q :: qs => minCoord1 (natMinFast m q.1) qs

/-- Second-coordinate minimum over a shifted point list. -/
def minCoord2 (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => m
  | q :: qs => minCoord2 (natMinFast m q.2) qs

/-- Tail-recursive bitmask packing relative to `(mu, mv)`. -/
def packBitsAux (stride mu mv acc : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => acc
  | q :: qs =>
    let du := Nat.sub q.1 mu
    let dv := Nat.sub q.2 mv
    let bit := Nat.shiftLeft 1 (Nat.add (Nat.mul du stride) dv)
    packBitsAux stride mu mv (Nat.lor acc bit) qs

/-- Translate a shifted point list to coordinatewise minimum `(0, 0)` and pack as a bitmask. -/
def shiftPackMask (stride : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps =>
    let mu := minCoord1 p.1 ps
    let mv := minCoord2 p.2 ps
    packBitsAux stride mu mv 0 (p :: ps)

/-- Minimum bitmask across $D_6$ orientations `1..k`. -/
def minOf12 (stride off : ℕ) (pts : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, best => best
  | k + 1, best =>
    let cur := shiftPackMask stride (pts.map (d6ActShifted off (Nat.add k 1)))
    minOf12 stride off pts k (natMinFast best cur)

/-- Canonical $D_6 \ltimes \mathbb{Z}^2$ bitmask invariant of a configuration in `[0, 2r]^2`. -/
def canonicalHexMask (r : ℕ) (pts : List (ℕ × ℕ)) : ℕ :=
  let off := Nat.mul 2 r
  let stride := Nat.add (Nat.mul 2 r) 1
  let c0 := shiftPackMask stride (pts.map (d6ActShifted off 0))
  minOf12 stride off pts 11 c0

/-- Decidable $D_6 \ltimes \mathbb{Z}^2$ congruence check on configurations inside `[0, 2r]^2`. -/
def HexCongruentBounded (r : ℕ) (A B : List (ℕ × ℕ)) : Prop :=
  canonicalHexMask r A = canonicalHexMask r B

instance instDecidableHexCongruentBounded (r : ℕ) (A B : List (ℕ × ℕ)) :
    Decidable (HexCongruentBounded r A B) :=
  Nat.decEq (canonicalHexMask r A) (canonicalHexMask r B)

/-- Deduplicating merge of two sorted `ℕ` lists. -/
def mergeNatLists : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if Nat.beq x y then mergeNatLists fuel (x :: xs) ys
    else if Nat.ble x y then x :: mergeNatLists fuel xs (y :: ys)
    else y :: mergeNatLists fuel (x :: xs) ys

/-- Alternating list split for low-depth merge sort. -/
def splitAlt : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (ls, rs) := splitAlt rest
    (x :: ls, y :: rs)

/-- Logarithmic-depth sorting and deduplication of canonical bitmasks. -/
def sortUniqueNatAux : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | fuel + 1, xs =>
    let (ls, rs) := splitAlt xs
    let sl := sortUniqueNatAux fuel ls
    let sr := sortUniqueNatAux fuel rs
    mergeNatLists (Nat.add sl.length sr.length) sl sr

/-- Deduplicate a list of canonical `ℕ` bitmasks in $O(\log N)$ recursion depth. -/
def sortUniqueNat (xs : List ℕ) : List ℕ :=
  sortUniqueNatAux xs.length xs

/-- Bounded integer square root search over `ℕ`. -/
def isqrtFast (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    let next := Nat.add acc 1
    if Nat.ble (Nat.mul next next) n then isqrtFast n fuel next else acc

/-- Exact coordinate box radius $\lfloor \sqrt{\lfloor 4 d_2 / 3 \rfloor} \rfloor$. -/
def hexDiskRadius (d2 : ℕ) : ℕ :=
  let bound := Nat.div (Nat.mul 4 d2) 3
  isqrtFast bound bound 0

/-- Tail-recursive construction of `[0, 1, ..., n - 1]`. -/
def mkRangeAux : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc => mkRangeAux k (k :: acc)

/-- Shifted Loeschian disk `{p ∈ [0, 2r]^2 | ‖p - (r, r)‖^2 ≤ d2}`. -/
def hexDiskNat (r d2 : ℕ) : List (ℕ × ℕ) :=
  let orig := (r, r)
  let coords := mkRangeAux (Nat.add (Nat.mul 2 r) 1) []
  (coords.foldr (fun u acc => (coords.map fun v => (u, v)) ++ acc) []).filter fun p =>
    Nat.ble (natHexDistSq p orig) d2

/-- Action of $D_6$ centered at `(r, r)` inside `[0, 2r]^2`. -/
def d6AroundCenter (r k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let off := Nat.mul 2 r
  let img := d6ActShifted off k p
  let ctr := d6ActShifted off k (r, r)
  (Nat.sub (Nat.add img.1 r) ctr.1, Nat.sub (Nat.add img.2 r) ctr.2)

/-- Lexicographic minimum across $D_6$ orientations `1..k` around `(r, r)`. -/
def minVec12 (r : ℕ) (p : ℕ × ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, best => best
  | k + 1, best =>
    let cur := d6AroundCenter r (Nat.add k 1) p
    minVec12 r p k (if ptLeFast cur best then cur else best)

/-- Canonical $D_6$-orbit representative of a shell point around `(r, r)`. -/
def canonicalVecAround (r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  minVec12 r p 11 (d6AroundCenter r 0 p)

/-- Fast membership check on `List (ℕ × ℕ)`. -/
def containsPtFast (q : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | x :: xs => ptEqFast q x || containsPtFast q xs

/-- Collect distinct canonical shell representatives. -/
def collectShellReps (r : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
    let rest := collectShellReps r ps
    let rep := canonicalVecAround r p
    if containsPtFast rep rest then rest else rep :: rest

/-- Distinct $D_6$-orbit representatives on the Loeschian shell at squared distance `d2`. -/
def shellOrbitRepsNat (r d2 : ℕ) : List (ℕ × ℕ) :=
  let orig := (r, r)
  collectShellReps r ((hexDiskNat r d2).filter fun p => Nat.beq (natHexDistSq p orig) d2)

/-- Precompute `(point, bitIndex, forwardNeighborMask)` once per Reuleaux lens. -/
def buildLensNodes (d2 : ℕ) : List (ℕ × ℕ) → ℕ → List ((ℕ × ℕ) × ℕ × ℕ)
  | [], _ => []
  | p :: ps, idx =>
    let (_, mask) := ps.foldl (fun (j, m) q =>
      let m' := if Nat.ble (natHexDistSq p q) d2 then Nat.lor m (Nat.shiftLeft 1 j) else m
      (Nat.add j 1, m')) (Nat.add idx 1, 0)
    (p, idx, mask) :: buildLensNodes d2 ps (Nat.add idx 1)

/-- Structurally recursive pruned clique enumeration using precomputed bitmasks. -/
def cliquesLensFast :
    ℕ → ℕ → List ((ℕ × ℕ) × ℕ × ℕ) → List (List (ℕ × ℕ))
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, _ + 1, [] => []
  | fuel + 1, k + 1, (pt, _, adjM) :: rest =>
    if Nat.blt rest.length k then []
    else
      let nbrs := rest.filter fun q =>
        !(Nat.beq (Nat.land adjM (Nat.shiftLeft 1 q.2.1)) 0)
      (cliquesLensFast fuel k nbrs).map (pt :: ·) ++ cliquesLensFast fuel (k + 1) rest

/-- Collect raw canonical bitmasks across all $D_6$ shell orbit representatives. -/
def rawMasksForReps (n d2 r : ℕ) (orig : ℕ × ℕ) (disk : List (ℕ × ℕ)) :
    List (ℕ × ℕ) → List ℕ
  | [] => []
  | rep :: reps =>
    let interior := disk.filter fun p =>
      !(ptEqFast p orig) && !(ptEqFast p rep) && Nat.ble (natHexDistSq p rep) d2
    let nodes := buildLensNodes d2 interior 0
    let raw := cliquesLensFast interior.length (Nat.sub n 2) nodes
    (raw.map fun c => canonicalHexMask r (orig :: rep :: c)) ++
      rawMasksForReps n d2 r orig disk reps

/-- Distinct canonical bitmasks of $n$-point $A_2$ sets at squared diameter `d2`. -/
def hexClassesAtDiamSq (n d2 : ℕ) : List ℕ :=
  let r := hexDiskRadius d2
  let orig := (r, r)
  let disk := hexDiskNat r d2
  let reps := shellOrbitRepsNat r d2
  sortUniqueNat (rawMasksForReps n d2 r orig disk reps)

/-- Ascending search over $d_2 \in [1, (n - 1)^2]$ for the minimal feasible $n$-point diameter. -/
def findMinHexClasses (n : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | d2, fuel + 1 =>
    let cls := hexClassesAtDiamSq n d2
    match cls with
    | [] => findMinHexClasses n (Nat.add d2 1) fuel
    | _ => cls

/--
`h_hex n` counts the number of $D_6 \ltimes \mathbb{Z}^2$-incongruent $n$-point subsets of the
$A_2$ Eisenstein lattice that minimise the diameter. Every equality query `h_hex n = m` is
decidable via `instDecidableEqNat`.
-/
def h_hex (n : ℕ) : ℕ :=
  if Nat.ble n 1 then 1
  else
    let m := Nat.sub n 1
    (findMinHexClasses n 1 (Nat.mul m m)).length

instance instDecidableHexCountEq (n m : ℕ) : Decidable (h_hex n = m) :=
  Nat.decEq (h_hex n) m

/--
For $n = 7$, the centered regular hexagon $H_1$ of diameter $2$ ($D^2 = 4$) is the unique
diameter-minimising $7$-point subset of the $A_2$ Eisenstein lattice up to congruence.
-/
@[category test, AMS 52]
theorem erdos_103.variants.h_hex_seven : h_hex 7 = 1 := by
  decide

/--
For $n = 10$, the minimum squared diameter on the $A_2$ Eisenstein lattice is $D^2 = 9$,
attained by exactly $15$ incongruent $10$-point subsets ($14$ two-point deletions of the
$12$-point truncated equilateral triangle together with the side-$3$ triangular patch $T_4$).
-/
@[category test, AMS 52]
theorem erdos_103.variants.h_hex_ten : h_hex 10 = 15 := by
  decide

/--
For $n = 12$, the $12$-point truncated equilateral triangle of diameter $3$ ($D^2 = 9$) is the
unique diameter-minimising $12$-point subset of the $A_2$ Eisenstein lattice up to congruence.
-/
@[category test, AMS 52]
theorem erdos_103.variants.h_hex_twelve : h_hex 12 = 1 := by
  decide

/--
For $n = 13$, the $13$-point centered hexagram (Star of David) of diameter $2\sqrt{3}$ ($D^2 = 12$)
is the unique diameter-minimising $13$-point subset of the $A_2$ Eisenstein lattice up to
congruence.
-/
@[category test, AMS 52]
theorem erdos_103.variants.h_hex_thirteen : h_hex 13 = 1 := by
  decide

end Erdos103
