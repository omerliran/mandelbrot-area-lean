module

public import MandelbrotArea.PerturbReturn
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An attracting cycle of a scaled return gives a full exact period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

public lemma norm_parameter (h : a ∈ domain H) : ‖a‖ ≤ 4 :=
  mem_closedBall_zero_iff.mp (domain_bounded H h)

public lemma regular_scale (m : Step H 128 δ) (h : ‖a‖ ≤ 4) :
    Shape.scale H (lift H a) ≠ 0 :=
  m.regular _ (by rw [project_lift];exact h.trans (by norm_num))

public lemma cycle_scale (d : Shape.scale H (lift H a) ≠ 0) (k : ℕ) (y : ℂ) :
    (act (kernel H) a)^[k] (Shape.phase H (lift H a) y) =
      Shape.phase H (lift H a) ((quad (lift H a))^[period H*k] y) := by
  rw [scaled_iterate d,iterate_phase d]

public lemma cycle_weight (d : Shape.scale H (lift H a) ≠ 0) (k : ℕ) (y : ℂ) :
    mult (kernel H) k a (Shape.phase H (lift H a) y) =
      mulAt (lift H a) y (period H*k) := by
  have e : Shape.phase H (lift H a) y / Shape.scale H (lift H a) = y :=
    mul_div_cancel_left₀ _ d
  rw [mult,scaled_iterate d,iterate_deriv H d,e]

public lemma forward_fixed (m : Step H 128 δ)
    (h : Inside (kernel H) k a (Shape.phase H (lift H a) y)) :
    ExactMark (lift H a) y (period H*k) := by
  have l := h.capture.1.interior
  have d := regular_scale m l.le
  have u (i : ℕ) : ‖Shape.phase H (lift H a) ((quad (lift H a))^[period H*i] y)‖ ≤ 5 := by
    rw [← cycle_scale d];exact h.bound i
  constructor
  · have e := h.fixed
    rw [cycle_scale d] at e
    exact mul_left_cancel₀ d e
  intro i v w e
  unfold point at e
  have o := period_pos H
  rcases (i % period H).eq_zero_or_pos with b|b
  · have j : period H*(i/period H) = i := by
      have s := Nat.mod_add_div i (period H)
      rwa [b,zero_add] at s
    have p : 0 < i / period H := by
      by_contra! s
      rw [Nat.eq_zero_of_le_zero s,mul_zero] at j
      omega
    have q : i / period H < k := (Nat.div_lt_iff_lt_mul o).mpr (by rwa [mul_comm])
    apply h.early _ ⟨p,q⟩
    rw [cycle_scale d,j,e]
  have p : ‖project H (lift H a)‖ ≤ 128 := by rw [project_lift]; linarith
  have t := m.avoid _ p _ ((u (i/period H)).trans (by norm_num)) _ b (Nat.mod_lt i o)
  rw [← iterate_add_apply,Nat.mod_add_div,e] at t
  exact t.not_ge (h.start.trans (by norm_num))

public theorem forward (m : Step H 128 δ) (k : ℕ) :
    locus (kernel H) k ⊆ slice H k := by
  rintro a ⟨x,h⟩
  have b := h.capture.1
  have j := b.interior.le
  have d := regular_scale m j
  have y : ∃ y, Shape.phase H (lift H a) y = x :=
    ⟨x/Shape.scale H (lift H a),mul_div_cancel₀ _ d⟩
  obtain ⟨y,rfl⟩ := y
  refine ⟨⟨by rw [project_lift];exact j,fun n ↦ ?_⟩,
    NeutralCycle.exact_layer (forward_fixed m h) ?_⟩
  · rw [← scaled_track d]
    exact (b.shift n).tight.le
  rw [← cycle_weight d]
  exact h.attracting

end
end MandelbrotArea.Periods.Perturbation
