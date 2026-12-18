module

public import MandelbrotArea.SurgeryYoungerZeros
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Bound the number of marked centers by zeros of an omitted-sign ratio
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


public theorem number (a : 0 < K) (b : 0 < B) (o : 0 ≤ η) (j : η < 1) :
    ∃ q : ℕ, ∀ {c : ℂ} {R : ℝ} {I : Finset (↑components)} {f : ℂ → ℂ},
      0 < R → AnalyticOnNhd ℂ f (closedBall c R) →
      (∀ z ∈ sphere c R, ‖f z‖ ≤ B) → 1 ≤ K*‖f c‖ →
      (∀ G ∈ I, f (central G).val = 0) →
      (∀ G ∈ I, dist c (central G).val ≤ η*R) → I.card ≤ q := by
  obtain ⟨q,t⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (mul_pos a b)) j
  refine ⟨q,?_⟩
  intro c R I f p u v w k l
  let g := fun G : ↑components ↦ (central G).val
  have h : Injective g := fun _ _ e ↦ by_contra fun d ↦ Cluster.central_separate d e
  let E := I.image g
  have z : ∀ x ∈ E, f x = 0 := by
    intro x hx
    obtain ⟨G,y,rfl⟩ := Finset.mem_image.mp hx
    exact k G y
  have m : ∏ x ∈ E, (dist c x / R) ≤ ∏ _ ∈ E, η := by
    apply Finset.prod_le_prod₀ (by intros; positivity)
    intro x hx
    obtain ⟨G,y,rfl⟩ := Finset.mem_image.mp hx
    exact (div_le_iff₀ p).mpr (l G y)
  rw [Finset.prod_const,show E.card = I.card from Finset.card_image_of_injective _ h] at m
  have s := (zeros_bound p E u v z).trans (mul_le_mul_of_nonneg_left m b.le)
  by_contra! q'
  have y := (pow_le_pow_of_le_one o j.le q'.le).trans_lt t
  rw [lt_div_iff₀ (mul_pos a b)] at y
  linarith only [w,y,mul_le_mul_of_nonneg_left s a.le]

end Younger

end
end MandelbrotArea.Periods.Surgery
