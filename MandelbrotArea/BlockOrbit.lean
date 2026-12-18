module

public import MandelbrotArea.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orbits along expanding blocks

The spine starts after the first square. Positions 1 through m are
the m successive right-hand iterates, with the last allowed farther
away from the repelling fixed point.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Window

variable (W : Window) {s u : ℂ} {m : ℕ}

@[expose] public def spine (s u : ℂ) (i : ℕ) := (W.F s)^[i] (W.flat s u)

public lemma spine_zero (s u : ℂ) : W.spine s u 0 = W.flat s u := rfl

public lemma spine_next (s u : ℂ) (i : ℕ) :
    W.spine s u (i+1) = W.F s (W.spine s u i) := iterate_succ_apply' _ _ _

public lemma spine_sq (s z : ℂ) (i : ℕ) :
    W.spine s (z^2) i = (W.F s)^[i+1] z := (iterate_succ_apply _ _ _).symm

public lemma spine_start (s : ℂ) : W.spine s 0 0 = W.start s := by
  simp [spine,start,F]

public lemma spine_second (s : ℂ) (i : ℕ) :
    W.spine s 0 (i+1) = (W.F s)^[i] (W.second s) := by
  rw [spine,iterate_succ_apply]
  simp [second,start,F]

public lemma spine_entire (i : ℕ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun x : ℂ × ℂ ↦ W.spine x.1 x.2 i) p := by
  induction i with
  | zero => exact W.flat_entire p
  | succ i ih =>
    simp only [spine_next]
    exact (W.flat_entire _).comp (analyticAt_fst.prod (ih.pow 2))

namespace Landing

variable {W} (h : W.Landing m s)
include h

public lemma finish : W.spine s 0 (m+1) = 0 := by rw [spine_second,h.path.hit]

end Landing

/-- A block need only follow the indicated itinerary. Its last value
need not be zero. -/
public structure Visit (m : ℕ) (s : ℂ) : Prop where
  near : Near s
  later : ∀ i : ℕ, i < m → Right (W.spine s 0 (i+1))

public lemma Landing.visit {W : Window} (h : W.Landing m s) : W.Visit m s :=
  ⟨h.near,fun i hi ↦ by rw [spine_second]; exact h.path.chain i hi⟩

namespace Visit

variable {W} (h : W.Visit m s)
include h

public lemma tight (g : W.Good) {z : ℂ} (hz : Right z) (ht : Right (W.F s z)) :
    ‖z-2‖ ≤ 1/4 := by
  have e : (z+2)*(z-2) = (W.F s z-2)-(s-(-2))-W.err (s,z^2) := by
    rw [W.split]; ring
  have p : ‖z+2‖ ≥ 13/4 := by
    have a := norm_sub_norm_le (4:ℂ) (z+2)
    rw [norm_sub_rev,show z+2-4=z-2 by ring,show ‖(4:ℂ)‖=4 by norm_num] at a
    linarith [show ‖z-2‖ ≤ 3/4 from hz]
  have d : ‖z+2‖*‖z-2‖ ≤ 3/4+1/25+1/1000 := by
    rw [← norm_mul,e]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (show ‖W.F s z-2‖ ≤ 3/4 from ht)
        (show ‖s-(-2)‖ ≤ 1/25 from h.near)))
      (g.approx s _ (by linarith [h.near.norm]) (by rw [norm_pow]; nlinarith [hz.norm,norm_nonneg z])))
  nlinarith [mul_le_mul_of_nonneg_right p (norm_nonneg (z-2))]

public lemma middle (g : W.Good) {i : ℕ} (hi : i < m) :
    7/4 ≤ ‖W.spine s 0 i‖ ∧ ‖W.spine s 0 i‖ ≤ 9/4 := by
  cases i with
  | zero =>
    rw [spine_start]
    constructor <;> linarith [g.start_bound h.near,g.start_lower h.near]
  | succ j =>
    have b := h.tight g (h.later j (by omega)) (by rw [← spine_next]; exact h.later _ hi)
    have a := norm_sub_norm_le (2:ℂ) (W.spine s 0 (j+1))
    have t := norm_sub_norm_le (W.spine s 0 (j+1)) 2
    rw [norm_sub_rev] at a
    rw [show ‖(2:ℂ)‖=2 by norm_num] at a t
    constructor <;> linarith

public lemma range (g : W.Good) {i : ℕ} (hi : i ≤ m) :
    5/4 ≤ ‖W.spine s 0 i‖ ∧ ‖W.spine s 0 i‖ ≤ 11/4 := by
  cases i with
  | zero =>
    rw [spine_start]
    constructor <;> linarith [g.start_bound h.near,g.start_lower h.near]
  | succ j =>
    have z := h.later j (by omega)
    exact ⟨z.lower,z.norm⟩

end Visit
end Window

end
end MandelbrotArea.Periods.Renorm
