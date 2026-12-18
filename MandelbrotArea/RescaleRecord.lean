module

public import MandelbrotArea.RescaleAccelerate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Fixed gains force acceleration at the preceding derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts

public theorem Two.last_growth {H : ℝ} (h : Two c w n B i j l)
    (s : c ∈ exceptional) (t : Transported c w n H)
    (b : price H (10^10) ≤ 2*B^2) (z : 10^18*K^2 ≤ B) :
    K*‖dyn c (j+1)‖ < ‖dyn c n‖ := by
  have p : NoShort c (j+1) := fun _ _ g ↦ s.2 (mem_iUnion.mpr ⟨_,g⟩)
  have r := z.trans_lt (h.accelerates s t b)
  have a : K < ‖deriv ((quad c)^[l]) (critical (j+1) c)‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith only [r])
  have e : n = l+(j+1) := by have := h.index; omega
  rw [e,dyn_add c (j+1) l,norm_mul]
  exact mul_lt_mul_of_pos_right a (norm_pos_iff.mpr p.nonzero)

/-- Failure of coverage forces acceleration before the final step at
all sufficiently late gains with bounded next derivative. -/
public theorem acceleration (s : c ∈ exceptional) (d : ¬Ample c)
    (a : 0 < A) (p : 0 < δ) (k : 1 ≤ K) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
      ∃ i j l, TwoMinima c n K i j l ∧ K*‖dyn c (j+1)‖ < ‖dyn c n‖ := by
  obtain ⟨D,_,h⟩ := aligned p
  let M := 10^126*K^2
  have y : 144 ≤ M := by unfold M; linarith only [one_le_pow₀ k (n:=2)]
  obtain ⟨B,b,v,m,e,t,z⟩ := ((eventually_ge_atTop (100000:ℝ)).and
    ((eventually_ge_atTop (2*D+1)).and
    ((eventually_gt_atTop (threshold (travelCost δ) M)).and
    ((eventually_ge_atTop (price (travelCost δ) M)).and
    ((eventually_ge_atTop (price (travelCost δ) (10^10))).and
    (eventually_ge_atTop (10^18*K^2))))))).exists
  have u : B ≤ 2*B^2 := by nlinarith only [b]
  have r : 2*D+1 ≤ (2*B^2)^2 := v.trans (u.trans (by nlinarith only [u,b]))
  filter_upwards [h s d a b r] with n q
  intro j' g
  obtain ⟨w,i,j,l,_,T,o⟩ := q j' g
  exact ⟨i,j,l,⟨o.pos,o.index,o.step.prior,o.short,
    realized s y (m.trans_le u) T o.step.toJump,o.cleared T k (e.trans u)⟩,
    o.last_growth s T (t.trans u) z⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
