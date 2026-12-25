module

public import MandelbrotArea.ExteriorSquareFar
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Piecewise
import Ray.Hartogs.Hartogs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Average

/-!
# Continuation along exterior rays and agreement of markings
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace AccessPlane
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Gluing Rim DiskIndex Corridor Seam Bornology
open MandelbrotArea.Periods.Parapuzzle.Collar
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}
variable {D : Set (ℂ × ℂ)} {W Y : Set ℂ} {P : ℂ × ℂ → ℂ → ℂ} {J : ℂ → ℂ → ℂ} {p : ℂ × ℂ}
variable {L : ℂ → Set ℂ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {u : Z} {A : Z → ℂ → ℂ}
variable {ρ : ℂ → ℂ} {B₀ : (ℂ × ℂ) × ℂ → ℂ}
variable {Δ : ℂ × ℂ → ℂ → ℂ}
variable {B₁ C₁ : Set ℂ}
variable {Φ Ψ : ℂ ≃ₜ ℂ} {t : ℂ × ℂ}
open MomentDbar Normalize
variable {A₀ : ℂ ≃ₜ ℂ}

variable {J₀ L₀ : ℂ × ℂ → ℂ → ℂ} {q : ℂ × ℂ}

variable {D₀ : ℂ →L[ℝ] ℂ} {β : ℂ → ℝ} {v : ℂ}

variable {H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {S₁ S₂ U₁ U₂ V₁ V₂ : Set ℂ}

/-- If two exterior coordinates give the same quadratic label, their
agreement near infinity propagates along each entire closed ray. -/
public theorem Branch.same (h : Branch f a) (k : Branch g a)
    (i : 2 ≤ ‖x‖) : f x = g x := by
  let P := fun z : ℂ ↦ ∀ s : ℝ, 1 ≤ s → f (s • z) = g (s • z)
  have r (s : ℝ) (z : ℂ) (u : 1 ≤ s) : ‖z‖ ≤ ‖s • z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans u)]
    exact le_mul_of_one_le_left (norm_nonneg _) u
  have m := h.far k
  rw [← cobounded_eq_cocompact,atTop_basis.cobounded_of_norm.eventually_iff] at m
  obtain ⟨B,_,e⟩ := m
  have l : ∀ᶠ z in cocompact ℂ, P z := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop B)] with z a
    exact fun s j ↦ e (show B ≤ ‖s • z‖ from a.trans (r s z j))
  suffices P x by simpa only [one_smul] using this 1 (le_refl _)
  apply descend (P:=P) (le_refl 2) l _ x i
  intro z u v
  let F := fun s : ℝ ↦ f (s • z)
  let G := fun s : ℝ ↦ g (s • z)
  have c : Continuous F := h.continuous.comp (continuous_id.smul continuous_const)
  have d : Continuous G := k.continuous.comp (continuous_id.smul continuous_const)
  let A := {s | F s = G s}
  let D := {s | F s = -G s}
  have cover : Ici (1:ℝ) ⊆ A ∪ D := by
    intro s j
    have b := u.trans (r s z j)
    have w := v (s^2) (one_le_pow₀ j)
    rw [← smul_pow, h.equation _ b,k.equation _ b,quad,quad] at w
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel w)
  obtain ⟨t,p,q⟩ := (eventually_ge_atTop (1:ℝ) |>.and
    (eventually_ge_atTop B)).exists
  have m₀ : (Ici (1:ℝ) ∩ A).Nonempty := by
    refine ⟨t,p,e (show B ≤ ‖t • z‖ from ?_)⟩
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans p)]
    exact q.trans (le_mul_of_one_le_right (zero_le_one.trans p) (by linarith))
  intro s j
  apply (cover j).resolve_right
  intro b
  obtain ⟨t,j,y,w⟩ := isPreconnected_closed_iff.mp isPreconnected_Ici A D
    (isClosed_eq c d) (isClosed_eq c d.neg) cover m₀ ⟨s,j,b⟩
  exact k.avoids _ (u.trans (r t z j)) (neg_eq_self.mp (Eq.trans (Eq.symm w) y))

public lemma unround (h : Frame f U S Φ) (i : 2 ≤ ‖x‖) : Φ.symm x ∉ S := by
  intro e
  have t : Φ (Φ.symm x) ∈ ball (0:ℂ) 2 := h.round ▸ mem_image_of_mem _ e
  rw [Φ.apply_symm_apply] at t
  exact i.not_gt (mem_ball_zero_iff.mp t)

public lemma branch (h : Frame f U S Φ) (o : Model f U S Φ H₁ a)
    (v : ∀ᶠ z in cocompact ℂ, Φ z = z) : Branch (fun z ↦ H₁ (Φ.symm z)) a := by
  refine ⟨H₁.continuous.comp Φ.symm.continuous,o.normalized.congr' ?_,?_,?_⟩
  · filter_upwards [v] with z i
    rw [show Φ.symm z = z from Φ.injective (by rw [Φ.apply_symm_apply,i])]
  · intro z i
    rw [← o.relation]
    simp [plane,outer,unround h i]
  intro z i e
  exact unround h i ((H₁.injective (e.trans o.chart.zero.symm)).symm ▸ h.critical)

public lemma agrees (d : Frame f U S Φ) (e : Frame g V T Ψ)
    (h : Model f U S Φ H₁ a) (k : Model g V T Ψ H₂ a)
    (u : ∀ᶠ z in cocompact ℂ, Φ z = z) (v : ∀ᶠ z in cocompact ℂ, Ψ z = z)
    (i : x ∉ S) : H₂.symm (H₁ x) = Ψ.symm (Φ x) := by
  have m := (branch d h u).same (branch e k v) (outside d i)
  rwa [Φ.symm_apply_apply,← H₂.symm_apply_eq] at m

end AccessPlane
end
end MandelbrotArea.Periods.Parapuzzle
