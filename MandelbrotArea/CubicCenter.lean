module

public import MandelbrotArea.DerivativeLemniscates
public import MandelbrotArea.DeepReturn
public import MandelbrotArea.PeriodCosts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounds for critical parameter derivatives and component area

Only the orbit of the center and the exact period enter the lower bound.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open MeasureTheory

public lemma NoShort.nonzero (s : NoShort c n) : dyn c n ≠ 0 := by
  intro e
  exact (by simpa [e] using cubic s : (1:ℝ) ≤ 0).not_gt one_pos

public lemma NoShort.inverse (s : NoShort c n) : ‖dyn c n‖⁻¹ ≤ ((n:ℝ)+1)^3 := by
  rw [← one_div,div_le_iff₀ (norm_pos_iff.mpr s.nonzero)]
  exact cubic s

public lemma NoShort.mass (s : NoShort c n) : weights c n ≤ ((n:ℝ)+1)^4 := by
  unfold weights
  apply le_trans (b:=∑ _i ∈ Finset.range (n+1), ((n:ℝ)+1)^3)
  · apply Finset.sum_le_sum
    intro i h
    have v : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp h)
    exact (s.weaken v).inverse.trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right v 1) _)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

public theorem NoShort.parameter (s : NoShort c n) :
    ‖deriv (critical n) c‖ ≤ ‖dyn c n‖ * ((n:ℝ)+1)^4 :=
  (parameter_upper s.nonzero).trans (mul_le_mul_of_nonneg_left s.mass (norm_nonneg _))

variable (H : ↑components)

public lemma before (d : c ∈ H.val) : NoShort c (period H - 1) := by
  have := period_pos H
  exact fun _ l ↦ (mem_layer.mp (period_spec H d)).2 _ (by omega)

public theorem center_bound :
    jac H ≤ 2*(period H:ℝ)^4 * ‖dyn (central H) (period H - 1)‖^2 := by
  have d := (before H (Dirichlet.center_in H)).parameter
  rw [show ((period H-1:ℕ):ℝ)+1 = period H by
    exact_mod_cast Nat.sub_add_cancel (period_pos H)] at d
  rw [jac,centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2*‖dyn (central H) (period H-1)‖)).trans
    (le_of_eq (by ring))

public theorem orbit_area :
    π ≤ 4*(period H:ℝ)^8 * ‖dyn (central H) (period H - 1)‖^4 * volume.real H.val := by
  refine (center_estimate H).2.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  exact (pow_le_pow_left₀ (norm_nonneg _) (center_bound H) 2).trans (le_of_eq (by ring))

end
end MandelbrotArea.Periods.Renorm.Visits
