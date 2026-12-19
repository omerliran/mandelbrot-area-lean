module

public import MandelbrotArea.SurgeryFlightCutRing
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
# A logarithmic transfer budget for all prefixes on the same clear disk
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

open QuadTransfer.Bands.Test (Budget)

variable (l : i ≤ q)
include l

/- The logarithmic estimate of QuadPrefixAllowance survives without depth. -/
public lemma inside (u : r ≤ ‖critical i c‖)
    (v : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖) :
    (∫ z in ball 0 (4*‖critical i c‖), ‖Cutoff.residual c i r z‖) ≤
      40*π + 4*π*Real.log (4*‖critical i c‖/r) +
        2*π*Real.log (20*‖critical i c‖/(r^2*‖dyn c i‖)) := by
  have p := h.pos
  have a := h.pos.trans_le u
  have y := norm_pos_iff.mp a
  have j := norm_pos_iff.mpr (h.regular l)
  let T := 4*‖critical i c‖
  have t : 0 < T := by unfold T; positivity
  let I := fun z ↦ 2/z^2 - start c i r z
  let L := fun z ↦ 1/(z-critical i c)^2 - principal c i i r z
  have w : IntegrableOn L (ball 0 T) := by
    simpa only [pole,zero_div,add_zero] using h.pole_integrable_to l le_rfl 0 T
  have b := h.initial_integrable_to l T
  have d := (Pushforward.diff_integrable (critical i c) T).const_mul ‖critical i c‖⁻¹
  have e : (∫ z in ball 0 T, ‖Cutoff.residual c i r z‖) ≤
      ∫ z in ball 0 T, ‖I z‖+‖L z‖+‖critical i c‖⁻¹ * ‖z⁻¹-(z-critical i c)⁻¹‖ := by
    apply setIntegral_mono_ae_restrict (h.residual_integrable_to l y T).norm
      ((b.norm.add w.norm).add d)
    apply ae_restrict_of_ae
    filter_upwards [Pushforward.ae_different 0,Pushforward.ae_different (critical i c)]
      with z a₀ b₀
    have m : Cutoff.residual c i r z = I z-L z+(critical i c)⁻¹*(z⁻¹-(z-critical i c)⁻¹) := by
      rw [Cutoff.residual,← localized y a₀ b₀,pole]
      unfold I L
      ring
    change ‖Cutoff.residual c i r z‖ ≤ ‖I z‖+‖L z‖+‖critical i c‖⁻¹*‖z⁻¹-(z-critical i c)⁻¹‖
    rw [m]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_inv]
    exact add_le_add (norm_sub_le _ _) le_rfl
  have b₀ : IntegrableOn (fun z ↦ ‖I z‖+‖L z‖) (ball 0 T) := b.norm.add w.norm
  rw [integral_add b₀ d,integral_add b.norm w.norm,integral_const_mul] at e
  have e₀ := initial_estimate h l (t:=T) (by unfold T; linarith only [a,u])
  have e₁ := terminal_estimate h l (d:=r^2*‖dyn c i‖/4) (by positivity) rfl
    (by linarith only [a,v])
  rw [show 5*‖critical i c‖/(r^2*‖dyn c i‖/4) = 20*‖critical i c‖/(r^2*‖dyn c i‖)
    by field_simp; ring] at e₁
  have e₂ := mul_le_mul_of_nonneg_left (Pushforward.near_diff (critical i c) t)
    (inv_nonneg.mpr a.le)
  rw [show ‖critical i c‖⁻¹ * (4*π*T) = 16*π by unfold T; field_simp; ring] at e₂
  unfold I L T at *
  linarith only [e,e₀,e₁,e₂]

public theorem allowance (u : r ≤ ‖critical i c‖)
    (v : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖) (t : ℝ) :
    (∫ z in ball 0 t, ‖Cutoff.residual c i r z‖) ≤
      48*π + 4*π*Real.log (4*‖critical i c‖/r) +
        2*π*Real.log (20*‖critical i c‖/(r^2*‖dyn c i‖)) := by
  let T := max t (4*‖critical i c‖)
  have a := tail_estimate h l u v (le_max_right t _)
  have b := (h.residual_integrable_to l (norm_pos_iff.mp (h.pos.trans_le u)) T).norm
  rw [setIntegral_sdiff measurableSet_ball b (ball_subset_ball (le_max_right _ _))] at a
  have sub : ball (0:ℂ) t ⊆ ball 0 T := ball_subset_ball (le_max_left _ _)
  refine (setIntegral_mono_set b (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ e ↦ sub e)).trans ?_
  linarith only [a,inside h l u v]

public lemma width : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖ := by
  linarith only [h.clear.slope l,norm_nonneg (critical i c)]

/-- The transfer error is controlled by two scale ratios alone.
The source cutoff and terminal image may meet earlier patches. -/
public theorem budget (u : r ≤ ‖critical i c‖) (g : Chain c i b) :
    Budget c (mass b i) (adjusted c i r b)
      (48*π + 4*π*Real.log (4*‖critical i c‖/r) +
        2*π*Real.log (20*‖critical i c‖/(r^2*‖dyn c i‖))) :=
  ⟨h.adjusted_integrable_to l b _,Cutoff.residual c i r,
    h.residual_integrable_to l (norm_pos_iff.mp (h.pos.trans_le u)) _,
    h.equation_to l g,h.allowance l u (h.width l) 4⟩

end Window

end FlightCut

end
end MandelbrotArea.Periods.Surgery
