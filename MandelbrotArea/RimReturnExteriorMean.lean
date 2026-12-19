module

public import MandelbrotArea.RimReturnExteriorConstruct
public import MandelbrotArea.QuadBandSignal
public import Ray.Misc.Complex
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Area control of a holomorphic value by its surrounding annulus
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
open Pushforward (band_measurable band_constant)
variable {E : Set ℂ} {δ ρ : ℝ}

public lemma mean (p : 0 < r) (b : AnalyticOnNhd ℂ F (closedBall x (4*r))) :
    (∫ z in Pushforward.band, F (x+(r:ℂ)*z)) = (7*π) • F x := by
  let g := fun z : ℂ ↦ x+(r:ℂ)*z
  have h : AnalyticOnNhd ℂ (F ∘ g) (closedBall 0 4) := by
    intro z m
    have a : g z ∈ closedBall x (4*r) := by
      unfold g
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg p.le,mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp m) p.le
    exact (b _ a).comp (f:=g) (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  apply band_constant (F:=F ∘ g)
  · exact h.continuousOn.mono fun z t ↦ mem_closedBall_zero_iff.mpr t.2
  intro t m
  have y : closure (ball (0:ℂ) |t|) ⊆ closedBall 0 4 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by rw [abs_of_pos (by linarith only [m.1] : 0 < t)];exact m.2.le))
  have u : DiffContOnCl ℂ (F ∘ g) (ball 0 |t|) :=
    ⟨h.differentiableOn.mono (subset_closure.trans y),h.continuousOn.mono y⟩
  simpa [g] using (u.circleAverage (R:=t))

public lemma submean (p : 0 < r) (s : closedBall x (4*r) ⊆ U)
    (a : AnalyticOnNhd ℂ F U) (i : IntegrableOn F U) :
    r^2*‖F x‖ ≤ ∫ z in U, ‖F z‖ := by
  let g := fun z : ℂ ↦ x+(r:ℂ)*z
  have d (z : ℂ) : HasDerivAt g (r:ℂ) z := by
    simpa [g] using ((hasDerivAt_id' z).const_mul (r:ℂ)).const_add x
  have f : ∀ z ∈ Pushforward.band, HasFDerivWithinAt g (fderiv ℝ g z) Pushforward.band z :=
    fun z _ ↦ ((d z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have q : InjOn g Pushforward.band := fun _ _ _ _ e ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') (add_left_cancel e)
  have j : g '' Pushforward.band ⊆ U := by
    rintro _ ⟨z,h,rfl⟩
    apply s
    unfold g
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg p.le,mul_comm]
    exact mul_le_mul_of_nonneg_right h.2.le p.le
  have t := setIntegral_mono_set i.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    (ae_of_all _ fun _ y ↦ j y)
  refine le_trans ?_ t
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume band_measurable f q]
  simp only [Complex.fderiv_det (d _).differentiableAt,abs_sq,smul_eq_mul,(d _).deriv,
    Complex.norm_real,Real.norm_of_nonneg p.le,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (norm_integral_le_integral_norm (μ:=volume.restrict Pushforward.band) (fun z ↦ F (g z)))
  unfold g
  rw [mean p (a.mono s),norm_smul,Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [Real.pi_gt_three])

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
