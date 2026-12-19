module

public import MandelbrotArea.SurgeryFlightResponseProfile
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
# One common correction for all members of a finite family
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightResponse

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet Prefix Punctures
open Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open FlightPressure
open Pushforward (invDyn poles)
open scoped Classical

variable {D V₀ : Set ℂ} {F G H : ℂ → ℂ} {u p : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ} {b₁ : ℕ → ℂ}
variable {K d η μ ν ρ θ X T : ℝ}

public theorem common (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ R r : ℝ, 1 ≤ R ∧ 0 < r ∧ ∀ {k : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    {m : ι → ℂ} {d : ι → Fin (N+1) → ℂ} {X : ι → ℝ},
    ‖critical k c‖ < r → Shielded c k B →
    (∀ i, 0 < X i) → (∀ i, Profile c k R (m i) (d i) (X i)) →
    ∃ a : Fin (N+1) → ℂ, ∀ i j, ‖d i j - m i * a j‖ ≤ 4*R*X i := by
  classical
  obtain ⟨R,r,w,p,D⟩ := bound s h b N
  refine ⟨R,r,w,p,?_⟩
  intro k ι _ _ m d X t W x H
  obtain ⟨i,_,a⟩ := Finset.univ.exists_max_image (fun i ↦ ‖m i‖/X i)
    Finset.univ_nonempty
  have r₀ := one_pos.trans_le w
  by_cases v : m i = 0
  · refine ⟨0,fun j l ↦ ?_⟩
    have z := a j (Finset.mem_univ j)
    rw [v,norm_zero,zero_div] at z
    have e : m j = 0 := by
      by_contra ne
      exact z.not_gt (div_pos (norm_pos_iff.mpr ne) (x j))
    have y : Profile c k R 0 (d j) (X j) := e ▸ H j
    rw [e,zero_mul,sub_zero]
    linarith only [D t W (x j).le y l,mul_pos r₀ (x j)]
  refine ⟨fun l ↦ d i l/m i,fun j l ↦ ?_⟩
  have e := (div_le_div_iff₀ (x j) (x i)).mp (a j (Finset.mem_univ j))
  have y : ‖m j/m i‖*X i ≤ X j := by
    rw [norm_div,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr v),mul_comm (X j)]
    exact e
  have V := (H j).subtract (H i) (m j/m i)
  rw [div_mul_cancel₀ _ v,sub_self] at V
  have L := D t W (by have := x j; have := x i; positivity) V l
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div] at L
  rw [← mul_div_assoc]
  linarith only [L,mul_le_mul_of_nonneg_left y r₀.le]

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
