module

public import MandelbrotArea.QuadCutIntegrable
public import MandelbrotArea.QuadCutEquation
public import MandelbrotArea.QuadCutRatio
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Integrability of the adjusted transfer equation
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
namespace Cutoff

public lemma start_measurable (c : ℂ) (n : ℕ) (r : ℝ) :
    Measurable (start c n r) := by
  have a : Continuous ((quad c)^[n]) := continuous_iff_continuousAt.mpr
    fun z ↦ (iterate_entire _ _ _ (mem_univ _)).continuousAt
  have k : Continuous (deriv ((quad c)^[n])) :=
    continuous_iff_continuousAt.mpr fun z ↦ (iterate_entire c n _ (mem_univ _)).deriv.continuousAt
  have e : Measurable (principal c n 0 r) := by
    rw [principal,Nat.sub_zero]
    exact Measurable.indicator (by fun_prop) (compact _ _ _).measurableSet
  have t : Measurable (quad c) := (continuous_iff_continuousAt.mpr fun z ↦
    (quad_deriv c z).continuousAt).measurable
  exact Measurable.mul (by fun_prop) (e.comp t)

namespace Tube
variable (h : Tube c n r R B)
include h

omit h in
public lemma initial_integrable_to (h₀ : Tube c q r R B) (en : n ≤ q) (t : ℝ) :
    IntegrableOn (fun z ↦ 2/z^2 - start c n r z) (ball 0 t) := by
  have e : Measurable (fun z ↦ 2/z^2 - start c n r z) :=
    Measurable.sub (by fun_prop) (start_measurable _ _ _)
  exact (integrableOn_const (C:=24/r^2) measure_ball_lt_top.ne).mono'
    e.aestronglyMeasurable (Eventually.of_forall (h₀.initial_bound_to en))

public lemma initial_integrable (t : ℝ) :
    IntegrableOn (fun z ↦ 2/z^2 - start c n r z) (ball 0 t) :=
  h.initial_integrable_to le_rfl t

omit h in
public theorem adjusted_integrable_to (h₀ : Tube c q r R B) (en : n ≤ q) (b : ℕ → ℂ) (t : ℝ) :
    IntegrableOn (adjusted c n r b) (ball 0 t) := by
  have m := (h₀.initial_integrable_to en t).add (Pushforward.center (b n - mass b n) t)
  have y := integrable_finsetSum
    (f:=fun i z ↦ pole (critical i c) (b i) z - principal c n i r z)
    (Finset.range n) (fun i l ↦ h₀.pole_integrable_to en (Finset.mem_range.mp l).le _ t)
  apply (m.add y).congr_fun _ measurableSet_ball
  intro z _
  simp only [adjusted,form,background,differential,Pi.add_apply,Finset.sum_sub_distrib]
  ring

public theorem adjusted_integrable (b : ℕ → ℂ) (t : ℝ) :
    IntegrableOn (adjusted c n r b) (ball 0 t) :=
  h.adjusted_integrable_to le_rfl b t

omit h in
public theorem residual_integrable_to (h₀ : Tube c q r R B) (en : n ≤ q) (p : critical n c ≠ 0) (t : ℝ) :
    IntegrableOn (residual c n r) (ball 0 t) := by
  have m := (h₀.initial_integrable_to en t).add (Pushforward.center (1/critical n c) t)
  have y := h₀.pole_integrable_to en le_rfl (1/critical n c) t
  apply (m.sub y).congr_fun_ae
  filter_upwards [ae_restrict_of_ae (μ:=volume) (s:=ball (0:ℂ) t) (Pushforward.ae_different 0),
    ae_restrict_of_ae (Pushforward.ae_different (critical n c))] with z u v
  simp only [Pi.sub_apply,Pi.add_apply,residual,← localized p u v]
  ring

public theorem residual_integrable (p : critical n c ≠ 0) (t : ℝ) :
    IntegrableOn (residual c n r) (ball 0 t) :=
  h.residual_integrable_to le_rfl p t

end Tube

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
