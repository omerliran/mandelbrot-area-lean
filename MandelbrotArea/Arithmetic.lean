module

public import MandelbrotArea.Cells
import Mathlib.Tactic.Ring

/-!
# Exact rational implementation of the cell test
-/

open Set Filter MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Grid

@[expose] public section

abbrev Point := ℚ × ℚ

def step (a z : Point) : Point :=
  (z.1*z.1 - z.2*z.2 + a.1, z.1*z.2 + z.2*z.1 + a.2)

def tangent (z u : Point) : Point :=
  (2*(z.1*u.1-z.2*u.2), 2*(z.1*u.2+z.2*u.1))

def sq (z : Point) : ℚ := z.1*z.1 + z.2*z.2

def delta (x y : Point) : Point := (x.1-y.1,x.2-y.2)

def initial (a : Point) : ℕ → Point
  | 0 => a
  | n+1 => step a (initial a n)

def track (a p : Point) : ℕ → Point × Point
  | 0 => (p,(1,0))
  | n+1 =>
    let t := track a p n
    (step a t.1, tangent t.1 t.2)

def bound (a p : Point) (r d : ℚ) : ℕ → ℚ
  | 0 => r
  | n+1 =>
    let t := track a p n
    let e := bound a p r d n
    (2 + sq t.1 + sq t.2 + 2*e)*e + d

def halfPower (j : ℕ) : ℚ := (1/2:ℚ)^j

def base (n : ℕ) (k : ℕ × ℕ) : Point :=
  (-3 + k.1 * halfPower n, -3 + k.2 * halfPower n)

/-- Finite test for one proposed witness. -/
def checkCell (a : Point) (d : ℚ) (q m j : ℕ) : Bool :=
  let p := initial a m
  let t := track a p q
  let r := halfPower j
  decide (sq t.2 < 1/16 ∧ sq (delta t.1 p) < r^2/16 ∧
    bound a p r d q < 1/4 ∧ bound a p 0 d q < r/4)

/-- Exhaust all triples of indices up to the requested order. -/
def accepts (n : ℕ) (k : ℕ × ℕ) : Bool :=
  let l := List.range (n+1)
  l.any fun q ↦ l.any fun m ↦ l.any fun j ↦
    checkCell (base n k) (2 * halfPower n) q m j

def selected (n : ℕ) := (indices n).filter (fun k ↦ accepts n k = true)

/-- One rational number per mesh. -/
def inside (n : ℕ) : ℚ := (selected n).card * halfPower n ^ 2

/-- A second test certifies escape for a whole cell. -/
def exits (n : ℕ) (k : ℕ × ℕ) : Bool :=
  let a := base n k
  let d := 2 * halfPower n
  (List.range (n+1)).any fun m ↦
    decide ((2 + bound a a d d m)^2 < sq (initial a m))

def escaped (n : ℕ) := (indices n).filter (fun k ↦ exits n k = true)

def outside (n : ℕ) : ℚ := (escaped n).card * halfPower n ^ 2

def gap (n : ℕ) : ℚ := 36 - outside n - inside n

end

noncomputable section

@[expose] public def val (z : Point) : ℂ := ⟨z.1,z.2⟩

private lemma val_step (a z : Point) : val (step a z) = quad (val a) (val z) := by
  apply Complex.ext <;> simp [val, step, quad, pow_two]

private lemma val_tangent (z u : Point) :
    val (tangent z u) = 2 * val z * val u := by
  apply Complex.ext <;> simp [val, tangent] <;> ring

private lemma val_delta (x y : Point) : val (delta x y) = val x - val y := by
  apply Complex.ext <;> simp [val, delta]

private lemma val_sq (z : Point) : (sq z : ℝ) = ‖val z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [val,sq]

private lemma val_initial (a : Point) (m : ℕ) :
    val (initial a m) = critical m (val a) := by
  induction m with
  | zero => rfl
  | succ n ih => rw [initial, val_step, ih]; rfl

private lemma val_track (a p : Point) (n : ℕ) :
    val (track a p n).1 = (orbit (val a) (val p) n).1 ∧
    val (track a p n).2 = (orbit (val a) (val p) n).2 := by
  induction n with
  | zero => simp [track, orbit, val, Complex.ext_iff]
  | succ n ih => simp only [track, orbit, val_step, val_tangent, ih.1, ih.2, and_self]

private lemma val_bound (a p : Point) (r d : ℚ) (n : ℕ) :
    (bound a p r d n : ℝ) = error (val a) (val p) r d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bound, error]
    push_cast
    rw [ih, val_sq, val_sq, (val_track _ _ _).1, (val_track _ _ _).2]

public lemma val_halfPower (j : ℕ) : (halfPower j : ℝ) = mesh j := by
  simp [halfPower, mesh]

public lemma val_base (n : ℕ) (k : ℕ × ℕ) : val (base n k) = corner n k := by
  apply Complex.ext <;> simp [val, base, corner, coord, val_halfPower]

public theorem checkCell_iff (a : Point) (d : ℚ) (q m j : ℕ) :
    checkCell a d q m j = true ↔
      Passes (val a) (critical m (val a)) (mesh j) d q := by
  simp only [checkCell, decide_eq_true_eq]
  have cast (x y : ℚ) : x < y ↔ (x:ℝ) < (y:ℝ) := by exact_mod_cast Iff.rfl
  simp only [cast, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_zero, val_sq, val_delta, val_bound, (val_track _ _ _).1,
    (val_track _ _ _).2, val_initial, val_halfPower, Passes]

public theorem selected_iff (n : ℕ) (k : ℕ × ℕ) :
    k ∈ selected n ↔ k ∈ indices n ∧ ∃ q ≤ n, ∃ m ≤ n, ∃ j ≤ n,
      Passes (corner n k) (critical m (corner n k)) (mesh j) (2 * mesh n) q := by
  rw [selected, Finset.mem_filter]
  simp only [accepts, List.any_eq_true, List.mem_range,
    Nat.lt_succ_iff, checkCell_iff, val_base, Rat.cast_mul, Rat.cast_ofNat, val_halfPower]

public theorem escaped_iff (n : ℕ) (k : ℕ × ℕ) :
    k ∈ escaped n ↔ k ∈ indices n ∧ ∃ m ≤ n,
      (2 + error (corner n k) (corner n k) (2*mesh n) (2*mesh n) m)^2 <
      ‖critical m (corner n k)‖^2 := by
  rw [escaped, Finset.mem_filter]
  have cast (x y : ℚ) : x < y ↔ (x:ℝ) < (y:ℝ) := by exact_mod_cast Iff.rfl
  simp only [exits, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq,
    cast, Rat.cast_pow, Rat.cast_add, val_sq, val_initial, val_bound, val_base, Rat.cast_mul,
    Rat.cast_ofNat, val_halfPower]

end
end MandelbrotArea.Periods.Grid
