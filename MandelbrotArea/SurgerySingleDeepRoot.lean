module

public import MandelbrotArea.SurgerySingleDeepGap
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
# Cost of any precritical point at the isolated depth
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


namespace Simple
variable (a₀ : Simple c j m r)
include a₀

public lemma distance (l : (quad c)^[j] y = 0) :
    ‖critical j c‖ ≤ 2*dist y c*‖dyn c j‖ := by
  have a := a₀.pos
  have b := norm_pos_iff.mpr (no_short_of_out a₀.outside j).nonzero
  by_cases t : 8*dist y c < 4*r/‖dyn c j‖
  · have x : InjOn ((quad c)^[j]) (ball c (4*r/‖dyn c j‖)) := by
      apply Cascade.image_disk _ (a₀.inverse (by positivity : 0 < 16*r) le_rfl)
      rw [(state _ _ _).2.deriv]
      change 4*(4*r/‖dyn c j‖)*‖dyn c j‖ ≤ _
      rw [mul_assoc,div_mul_cancel₀ _ b.ne']
      exact le_of_eq (by ring)
    have d := (physical_growth ((iterate_entire c j).mono (subset_univ _)) x t).1
    rw [l,dist_zero_left,← critical_eq,(state _ _ _).2.deriv] at d
    exact d
  push Not at t
  linarith only [a₀.deep,(div_le_iff₀ b).mp t]

public lemma root (l : (quad c)^[j] y = 0) :
    1 ≤ 128 * dist y c * ‖dyn c j‖^2 := by
  linarith only [a₀.floor,mul_le_mul_of_nonneg_right (a₀.distance l) (norm_nonneg (dyn c j))]

end Simple

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
