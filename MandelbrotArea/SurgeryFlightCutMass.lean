module

public import MandelbrotArea.SurgeryFlightCutRatio
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Integrability of the adjusted form and its residual at each prefix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightCut

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Cutoff
open FlightWindow
open scoped Classical

variable {q : ℕ} {b b' : ℕ → ℂ} {d θ η ρ : ℝ}

namespace Window
variable (h : Window c q r)
include h

/- As in QuadCutMass, integrate each pole only after subtracting its local principal part. -/
public lemma initial_integrable_to (en : n ≤ q) (t : ℝ) :
    IntegrableOn (fun z ↦ 2/z^2 - start c n r z) (ball 0 t) := by
  have e : Measurable (fun z ↦ 2/z^2 - start c n r z) :=
    Measurable.sub (by fun_prop) (start_measurable _ _ _)
  exact (integrableOn_const (C:=24/r^2) measure_ball_lt_top.ne).mono'
    e.aestronglyMeasurable (Eventually.of_forall (h.initial_bound_to en))

public theorem adjusted_integrable_to (en : n ≤ q) (b : ℕ → ℂ) (t : ℝ) :
    IntegrableOn (adjusted c n r b) (ball 0 t) := by
  have m := (h.initial_integrable_to en t).add (Pushforward.center (b n - mass b n) t)
  have y := integrable_finsetSum
    (f:=fun i z ↦ pole (critical i c) (b i) z - principal c n i r z)
    (Finset.range n) (fun i l ↦ h.pole_integrable_to en (Finset.mem_range.mp l).le _ t)
  apply (m.add y).congr_fun _ measurableSet_ball
  intro z _
  simp only [adjusted,form,background,differential,Pi.add_apply,Finset.sum_sub_distrib]
  ring

public theorem residual_integrable_to (en : n ≤ q) (p : critical n c ≠ 0) (t : ℝ) :
    IntegrableOn (Cutoff.residual c n r) (ball 0 t) := by
  have m := (h.initial_integrable_to en t).add (Pushforward.center (1/critical n c) t)
  have y := h.pole_integrable_to en le_rfl (1/critical n c) t
  apply (m.sub y).congr_fun_ae
  filter_upwards [ae_restrict_of_ae (μ:=volume) (s:=ball (0:ℂ) t) (Pushforward.ae_different 0),
    ae_restrict_of_ae (Pushforward.ae_different (critical n c))] with z u v
  simp only [Pi.sub_apply,Pi.add_apply,Cutoff.residual,← localized p u v]
  ring

end Window

end FlightCut

end
end MandelbrotArea.Periods.Surgery
