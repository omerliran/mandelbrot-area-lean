module

public import MandelbrotArea.WeakSpatialIdentify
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
# Uniqueness at infinity by radial growth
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

/-- Backward induction along the sequence of squares, down to a
specified exterior radius. -/
public lemma descend {P : ℂ → Prop} (l : 2 ≤ R)
    (m : ∀ᶠ z in cocompact ℂ, P z)
    (h : ∀ z, R ≤ ‖z‖ → P (z^2) → P z) : ∀ z, R ≤ ‖z‖ → P z := by
  rw [← cobounded_eq_cocompact,atTop_basis.cobounded_of_norm.eventually_iff] at m
  obtain ⟨B,_,j⟩ := m
  have v (n : ℕ) (z : ℂ) (t : R ≤ ‖z‖) (k : B ≤ ‖z‖ + n) : P z := by
    induction n generalizing z with
    | zero => exact j (by simpa using k : B ≤ ‖z‖)
    | succ n ih =>
      have a : ‖z‖ + 1 ≤ ‖z^2‖ := by rw [norm_pow];nlinarith
      rw [Nat.cast_succ] at k
      exact h z t (ih _ (by linarith) (by linarith))
  obtain ⟨n,g⟩ := exists_nat_gt B
  exact fun z e ↦ v n z e (by linarith [norm_nonneg z])

/-- An exterior inverse coordinate normalized by its first two
Laurent coefficients. The functional equation needs no differentiability. -/
public structure Branch (f : ℂ → ℂ) (a : ℂ) : Prop where
  continuous : Continuous f
  normalized : Tendsto (fun z ↦ f z - z) (cocompact ℂ) (𝓝 0)
  equation : ∀ z, 2 ≤ ‖z‖ → f (z^2) = quad a (f z)
  avoids : ∀ z, 2 ≤ ‖z‖ → f z ≠ 0

public lemma Branch.far (h : Branch f a) (k : Branch g a) :
    ∀ᶠ z in cocompact ℂ, f z = g z := by
  have u : ∀ᶠ z in cocompact ℂ, 2 ≤ ‖z‖ ∧ 1 ≤ ‖f z + g z‖ := by
    have t := h.normalized.add k.normalized
    rw [add_zero] at t
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 2),
      t.eventually (ball_mem_nhds _ one_pos)] with z m n
    have b := norm_sub_norm_le (2*z) (f z + g z)
    rw [norm_mul,Complex.norm_ofNat,norm_sub_rev,
      show f z + g z - 2*z = f z - z + (g z - z) by ring] at b
    exact ⟨m,by linarith [mem_ball_zero_iff.mp n]⟩
  rw [← cobounded_eq_cocompact,atTop_basis.cobounded_of_norm.eventually_iff] at u
  obtain ⟨B,_,u⟩ := u
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (max 2 B))]
    with z e
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε p
  simp only [zero_add]
  have t := h.normalized.sub k.normalized
  simp only [sub_sub_sub_cancel_right,sub_zero] at t
  apply descend (P:=fun x ↦ ‖f x - g x‖ ≤ ε) (le_max_left 2 B)
    ((t.eventually (ball_mem_nhds _ p)).mono (fun _ b ↦ (mem_ball_zero_iff.mp b).le)) _ z e
  intro y l v
  obtain ⟨i,j⟩ := u (show B ≤ ‖y‖ from (le_max_right _ _).trans l)
  rw [h.equation y i,k.equation y i,quad,quad,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul] at v
  exact (le_mul_of_one_le_left (norm_nonneg _) j).trans v

end AccessPlane
end
end MandelbrotArea.Periods.Parapuzzle
