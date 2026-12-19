module

public import MandelbrotArea.SurgeryFlightCutEquation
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
# Prefix cost on the initial and terminal annuli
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

open QuadTransfer.Bands.Test.Prefix (shell shell_bound shell_nonnegative shell_integrable)

/- Integrate the terminal annulus using the shell estimate of QuadPrefixRing. -/
public lemma terminal_estimate (l : i ≤ q) (p : 0 < d)
    (y : d = r^2*‖dyn c i‖/4) (k : d ≤ 5*‖critical i c‖) :
    (∫ z in ball 0 (4*‖critical i c‖),
      ‖1/(z-critical i c)^2 - principal c i i r z‖) ≤ 2*π*Real.log (5*‖critical i c‖/d) := by
  have v : ball (0:ℂ) (4*‖critical i c‖) ⊆ ball (critical i c) (5*‖critical i c‖) := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith only [mem_ball_zero_iff.mp hz])
  have w : IntegrableOn (fun z ↦ 1/(z-critical i c)^2 - principal c i i r z)
      (ball 0 (4*‖critical i c‖)) := by
    simpa only [pole,zero_div,add_zero] using h.pole_integrable_to l le_rfl 0 (4*‖critical i c‖)
  apply le_trans _ (shell_bound p k)
  apply setIntegral_mono_on w.norm
    ((Pushforward.shift_integrable _ (shell_integrable p _)).mono_set v) measurableSet_ball
  intro z _
  change ‖1/(z-critical i c)^2 - principal c i i r z‖ ≤ QuadTransfer.Bands.Test.Prefix.shell d (z-critical i c)
  rw [Cutoff.terminal]
  by_cases m : z ∈ patch c i r
  · rw [indicator_of_mem m,sub_self,norm_zero]
    exact shell_nonnegative _ _
  have q : z-critical i c ∈ (ball (0:ℂ) d)ᶜ := by
    intro e
    refine m (h.inner l ?_)
    rwa [mem_ball,dist_eq_norm,← y,← mem_ball_zero_iff]
  rw [indicator_of_notMem m,sub_zero,QuadTransfer.Bands.Test.Prefix.shell,indicator_of_mem q,norm_div,norm_one,norm_pow,one_div]

variable (l : i ≤ q)
include l

public lemma initial_estimate (a : r ≤ t) :
    (∫ z in ball 0 t, ‖2/z^2 - start c i r z‖) ≤
      24*π + 4*π*Real.log (t/r) := by
  have p := h.pos
  have g := h.initial_integrable_to l t
  have e : (∫ z in ball 0 r, ‖2/z^2 - start c i r z‖) ≤ 24*π := by
    have b : (∫ z in ball 0 r, ‖2/z^2 - start c i r z‖) ≤
        ∫ _ : ℂ in ball 0 r, 24/r^2 :=
      setIntegral_mono_on (h.initial_integrable_to l r).norm
        (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun z _ ↦ h.initial_bound_to l z
    rw [setIntegral_const,Univalent.Cut.ball_area _ p.le,smul_eq_mul] at b
    exact b.trans (le_of_eq (by field_simp))
  have q : (∫ z in ball 0 t \ ball 0 r, ‖2/z^2 - start c i r z‖) ≤
      ∫ z : ℂ in ball 0 t \ ball 0 r, 2*(‖z‖^2)⁻¹ := by
    apply setIntegral_mono_ae_restrict (g.mono_set sdiff_subset).norm
      ((Pushforward.double_integrable p t).const_mul 2)
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0:ℂ) r))] with z m u
    have v : r < ‖z‖ := lt_of_le_of_ne (le_of_not_gt (mt mem_ball_zero_iff.mpr m.2))
      (fun y ↦ u (by rw [mem_sphere,dist_zero_right,y]))
    have d : quad c z ∉ patch c 0 r := by
      rw [Cutoff.initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
      exact not_le.mpr (pow_lt_pow_left₀ v p.le (by decide))
    change ‖2/z^2 - start c i r z‖ ≤ 2*(‖z‖^2)⁻¹
    rw [Cutoff.start,absent d,mul_zero,sub_zero,norm_div,norm_pow,Complex.norm_two,div_eq_mul_inv]
  rw [setIntegral_sdiff measurableSet_ball g.norm (ball_subset_ball a),
    integral_const_mul,Pushforward.double_mass p a] at q
  linarith only [e,q]

public lemma exterior (u : r ≤ ‖critical i c‖)
    (v : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖) (w : 4*‖critical i c‖ ≤ ‖z‖) :
    ‖Cutoff.residual c i r z‖ ≤ 16*‖critical i c‖*(‖z‖^3)⁻¹ := by
  have p := h.pos
  have m := p.trans_le u
  have d : quad c z ∉ patch c 0 r := by
    rw [Cutoff.initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    exact not_le.mpr (pow_lt_pow_left₀ (by linarith only [p,u,w]) p.le (by decide))
  have e : z ∉ patch c i r := by
    intro g
    have t := mem_closedBall.mp (h.outer l g)
    rw [dist_eq_norm] at t
    linarith only [m,t,w,v,norm_sub_norm_le z (critical i c)]
  rw [Cutoff.residual,Cutoff.start,absent d,mul_zero,sub_zero,absent e,add_zero,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (by linarith only [w,m]) _)]
  exact defect_bound (by linarith only [m,w])

public lemma tail_estimate (u : r ≤ ‖critical i c‖)
    (v : r^2 * ‖dyn c i‖ ≤ ‖critical i c‖) (a : 4*‖critical i c‖ ≤ t) :
    (∫ z in ball 0 t \ ball 0 (4*‖critical i c‖), ‖Cutoff.residual c i r z‖) ≤ 8*π := by
  have m := h.pos.trans_le u
  have p : 0 < 4*‖critical i c‖ := by positivity
  have y := h.residual_integrable_to l (norm_pos_iff.mp m) t
  have b : (∫ z in ball 0 t \ ball 0 (4*‖critical i c‖), ‖Cutoff.residual c i r z‖) ≤
      ∫ z : ℂ in ball 0 t \ ball 0 (4*‖critical i c‖), 16*‖critical i c‖*(‖z‖^3)⁻¹ :=
    setIntegral_mono_on (y.mono_set sdiff_subset).norm
      ((Pushforward.triple_integrable p t).const_mul _)
      (measurableSet_ball.diff measurableSet_ball) (fun _ j ↦
        exterior h l u v (le_of_not_gt (mt mem_ball_zero_iff.mpr j.2)))
  rw [integral_const_mul] at b
  apply b.trans
  apply (mul_le_mul_of_nonneg_left (Pushforward.triple_mass p a) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

end Window

end FlightCut

end
end MandelbrotArea.Periods.Surgery
