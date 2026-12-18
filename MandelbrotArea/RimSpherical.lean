module

public import MandelbrotArea.RimString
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
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Distortion of the spherical derivative at any choice of scale
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Rigidity.Moving

public lemma upper_at (a : AnalyticOnNhd ℂ f disk) (b : InjOn f disk) (p : ‖v‖ < 1) :
    (1-‖v‖)^3 * ‖deriv f v‖ ≤ 2 * ‖deriv f 0‖ := by
  have t := Univalent.derivative_upper a b p
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr p) _)] at t
  linarith only [t,mul_le_mul_of_nonneg_left p.le (norm_nonneg (deriv f 0))]

public lemma lower_at (a : AnalyticOnNhd ℂ f disk) (b : InjOn f disk) (p : ‖v‖ < 1)
    (o : ∀ z ∈ disk, f z ≠ 0) :
    (1-‖v‖)^3 * ‖deriv f v‖ * ‖f 0‖^2 ≤ 2 * ‖deriv f 0‖ * ‖f v‖^2 := by
  have m := mem_ball_zero_iff.mpr p
  have t := upper_at (f:=f⁻¹) (fun z u ↦ (a _ u).inv (o _ u))
    (fun _ d _ e j ↦ b d e (inv_injective j)) p
  rw [deriv_inv'' (a _ m).differentiableAt (o _ m),norm_div,norm_neg,norm_pow,
    deriv_inv'' (a _ Charts.center_mem).differentiableAt (o _ Charts.center_mem),
    norm_div,norm_neg,norm_pow,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (o _ m)))
      (sq_pos_of_pos (norm_pos_iff.mpr (o _ Charts.center_mem)))] at t
  exact t

public lemma spherical_at (a : AnalyticOnNhd ℂ f disk) (b : InjOn f disk) (p : ‖v‖ < 1)
    (o : ∀ z ∈ disk, f z ≠ 0) (k : 0 < B) :
    (1-‖v‖)^3 * ‖deriv f v‖ * B / (B^2+‖f v‖^2) ≤
      2 * (‖deriv f 0‖ * B / (B^2+‖f 0‖^2)) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (upper_at a b p) (show 0 ≤ B^3 by positivity),
    mul_le_mul_of_nonneg_right (lower_at a b p o) k.le]

@[expose] public def density (c : ℂ) (B : ℝ) (j : ℕ) :=
  ‖dyn c j‖ * B / (B^2 + ‖critical j c‖^2)

public lemma Visit.spherical (h : Visit c R τ i f g v) (l : j < i) (b : 0 < B) :
    (1-‖v‖)^3 * ‖deriv g v‖ * density c B j ≤
      2 * (Moving.scale (images c g) j * B / (B^2+‖images c g j 0‖^2)) := by
  have m := h.chart.string
  have t := spherical_at (m.hol _ l.le) (m.inj _ l.le) h.rim
    (fun z a ↦ h.chart.noncritical l ⟨z,a,rfl⟩) b
  rw [(h.marked_image j).1,(h.marked_image j).2] at t
  rw [density,← mul_div_assoc,show (1-‖v‖)^3 * ‖deriv g v‖ * (‖dyn c j‖ * B) =
    (1-‖v‖)^3 * (‖dyn c j‖ * ‖deriv g v‖) * B by ring]
  exact t

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
