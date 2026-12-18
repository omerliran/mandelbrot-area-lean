module

public import MandelbrotArea.SurgeryOneBranchProfile
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A uniform finite bound for collisions on every complementary branch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem number (p : 0 < δ) (b : 0 < B) :
    ∃ q : ℕ, ∀ {c a d f}, 0 < d → dist a c = d →
      AnalyticOnNhd ℂ f (closedBall c ((1+δ/2)*d)) →
      (∀ z ∈ sphere c ((1+δ/2)*d), ‖f z‖ ≤ B) →
      Omits f c (d/2) → f a = 1 → ∀ E : Finset ℂ, (∀ x ∈ E, f x = 0) →
      (∀ x ∈ E, dist x c ≤ (1+δ/4)*d) → E.card ≤ q := by
  let η := (1+δ/4)/(1+δ/2)
  have o : 0 ≤ η := by unfold η; positivity
  have j : η < 1 := (div_lt_one (by positivity)).mpr (by linarith only [p])
  obtain ⟨C,v,y⟩ := central_floor (half_pos p) B
  have u := one_pos.trans_le v
  obtain ⟨q,t⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (mul_pos u b)) j
  refine ⟨q,?_⟩
  intro c a d f l e h k r z E w i
  have g := y l e h k r z
  have D : 0 < (1+δ/2)*d := by positivity
  have m : ∏ x ∈ E, (dist c x / ((1+δ/2)*d)) ≤ ∏ _ ∈ E, η := by
    apply Finset.prod_le_prod₀ (by intros; positivity)
    intro x hx
    rw [div_le_iff₀ D,dist_comm,show η*((1+δ/2)*d) = (1+δ/4)*d by unfold η;field_simp]
    exact i _ hx
  rw [Finset.prod_const] at m
  have s := (Younger.zeros_bound D E h k w).trans (mul_le_mul_of_nonneg_left m b.le)
  by_contra! q'
  have y := (pow_le_pow_of_le_one o j.le q'.le).trans_lt t
  rw [lt_div_iff₀ (mul_pos u b)] at y
  linarith only [g,y,mul_le_mul_of_nonneg_left s u.le]

end OneBranch

end
end MandelbrotArea.Periods.Surgery
