module

public import MandelbrotArea.SurgerySingleDeepThin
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
# An actual root of the unique small critical depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


public theorem Simple.nearby (a₀ : Simple c j m r) :
    ∃ z, (quad c)^[j] z = 0 ∧ dist z c ≤ 128*r^2 := by
  have p := a₀.pos
  obtain ⟨g,G,o⟩ := a₀.inverse (by positivity : 0 < 16*r) le_rfl
  let v := -critical j c/(16*r:ℝ)
  have d : dist v 0 ≤ 1/16 := by
    unfold v
    rw [dist_zero_right,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      div_le_iff₀ (by positivity)]
    linarith only [a₀.deep]
  have t : v ∈ disk := mem_ball.mpr (by linarith only [d])
  refine ⟨g v,?_,?_⟩
  · rw [G.solves v t]
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity)),add_neg_cancel]
  have f := (physical_growth G.ana G.inj (z:=v) (by linarith only [d])).1
  have k := G.slope Charts.center_mem
  rw [o] at f k
  change ‖dyn c j‖*‖deriv g 0‖ = _ at k
  have h : 1 ≤ 64*r*‖dyn c j‖ := by
    linarith only [a₀.floor,mul_le_mul_of_nonneg_right a₀.deep (norm_nonneg (dyn c j))]
  linarith only [f,k,mul_le_mul_of_nonneg_right d (norm_nonneg (deriv g 0)),
    mul_le_mul_of_nonneg_right h (norm_nonneg (deriv g 0)),congrArg (· * r) k]

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
