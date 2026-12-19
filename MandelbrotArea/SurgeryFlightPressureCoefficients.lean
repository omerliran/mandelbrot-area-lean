module

public import MandelbrotArea.SurgeryFlightPressureFinite
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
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
# Uniform bounds on the polynomial part of a tested form
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
variable {R₀ : ι → ℝ} {J : ℕ}
variable {B₀ : ι → Fin (N+1) → ℂ}

public theorem coefficients (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ R r : ℝ, 1 ≤ R ∧ 0 < r ∧ ∀ {k : ℕ} {F : ℂ → ℂ} {X M : ℝ} {b₀ : Fin (N+1) → ℂ},
    ‖critical k c‖ < r → Shielded c k B → Budget c 0 F X → 0 ≤ X → 0 ≤ M →
    (∀ z, TestedOn c k R z → ‖zoom (critical k c) F z - poly b₀ z‖ ≤ M) →
    ∑ j, ‖b₀ j‖ ≤ R*(X+M) := by
  obtain ⟨R,r,l,p,H⟩ := finite s h b N
  refine ⟨R,r,l,p,?_⟩
  intro k F X M b₀ t W D a m E
  by_contra! g
  let A := ∑ j, ‖b₀ j‖
  let w := (1:ℂ)/(A:ℂ)
  have q := one_pos.trans_le l
  have y : 0 < A := lt_of_le_of_lt (by positivity) g
  have v : ‖w‖ = 1/A := by
    rw [show w = (1:ℂ)/(A:ℂ) by rfl,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg y.le]
  have i : ‖w‖*X ≤ 1/R := by
    rw [v,div_mul_eq_mul_div,div_le_div_iff₀ y q]
    linarith only [g,mul_nonneg q.le m]
  have j : ∑ u, ‖(w • b₀) u‖ = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,← Finset.mul_sum]
    rw [v,show ∑ u, ‖b₀ u‖ = A by rfl,one_div,inv_mul_cancel₀ y.ne']
  have k₀ (u) : ‖(w • b₀) u‖ ≤ 1 :=
    le_trans (Finset.single_le_sum (f:=fun u ↦ ‖(w • b₀) u‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ u)) j.le
  obtain ⟨z,t₀,L⟩ := H t W ((Flight.Jet.multiply D w).increase i) k₀ j.ge
  have Z : poly (w • b₀) z = w*poly b₀ z := by
    simp only [poly,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [Z,zoom,mul_left_comm,← mul_sub,norm_mul,v,div_mul_eq_mul_div,
    div_lt_div_iff₀ q y] at L
  have w₀ := E z t₀
  unfold zoom at w₀
  linarith only [L,g,mul_nonneg q.le a,mul_le_mul_of_nonneg_left w₀ q.le]

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
