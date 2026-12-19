module

public import MandelbrotArea.RimReturnExteriorDisks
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
# A per-branch bound for the weighted area of an exterior landing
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
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Branch
variable (h₁ : Branch c r U k ψ)
include h₁

public lemma pointwise (v : z ∈ U) (i : IntegrableOn F (ringSet r U))
    (h : AnalyticOnNhd ℂ F (ringSet r U)) :
    r^2*(‖deriv ψ z‖^2*‖F (ψ z)‖) ≤
      4096*(share r U ψ*(∫ y in window r U ψ, ‖F y‖)) := by
  have p := h₁.clearance_pos
  have a := pow_le_pow_left₀ (norm_nonneg _) (h₁.large v).2 2
  have b : r^2*‖deriv ψ z‖^2 ≤ 4*(width r ψ)^2 := by
    unfold width
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg r)]
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans
  unfold share
  rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos p)]
  linarith only [mul_le_mul_of_nonneg_left (h₁.average v i h) (sq_nonneg (width r ψ))]

public theorem estimate (q : MeasurableSet E) (a : E ⊆ U)
    (i : IntegrableOn F (ringSet r U)) (h : AnalyticOnNhd ℂ F (ringSet r U)) :
    r^2*(∫ z in ψ '' E, ‖F z‖) ≤
      4096*volume.real E*(share r U ψ*(∫ y in window r U ψ, ‖F y‖)) := by
  have s := a.trans h₁.span
  have d (z) (m : z ∈ E) := (h₁.inv.ana z (s m)).differentiableAt
  have f : ∀ z ∈ E, HasFDerivWithinAt ψ (fderiv ℝ ψ z) E z :=
    fun z m ↦ ((d z m).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have b := h₁.inv.inj.mono s
  have y := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume q f b
    (fun z ↦ ‖F z‖)).mp ((i.mono_set ((image_mono a).trans h₁.contained)).norm)
  let A := share r U ψ*(∫ z in window r U ψ, ‖F z‖)
  have e : IntegrableOn (fun _ ↦ 4096*A) E (volume : Measure ℂ) :=
    integrableOn_const (measure_ne_top_of_subset (a.trans h₁.nice.outer) measure_ball_lt_top.ne)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume q f b,← integral_const_mul]
  refine (setIntegral_mono_on (y.const_mul (r^2)) e q ?_).trans_eq ?_
  · intro z m
    rw [Complex.fderiv_det (d z m),abs_sq,smul_eq_mul]
    exact h₁.pointwise (a m) i h
  rw [setIntegral_const,smul_eq_mul]
  unfold A
  ring

end Branch

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
