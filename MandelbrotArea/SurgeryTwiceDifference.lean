module

public import MandelbrotArea.SurgeryWindowsCoverage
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
# Divided differences for moving precritical branches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Twice

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Windows Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public lemma difference (h : AnalyticOnNhd ℂ g E) (i : ℕ) :
    AnalyticOnNhd ℂ (fun x ↦ (quad x)^[i] (g x)) E ∧
    ∃ F, AnalyticOnNhd ℂ F E ∧
      ∀ x, (quad x)^[i] (g x) - critical i x = F x * (g x-x) := by
  induction i with
  | zero =>
    refine ⟨h,fun _ ↦ 1,analyticOnNhd_const,fun x ↦ ?_⟩
    rw [iterate_zero_apply,critical_eq,iterate_zero_apply,one_mul]
  | succ i ih =>
    obtain ⟨k,F,f,d⟩ := ih
    refine ⟨?_,fun x ↦ ((quad x)^[i] (g x) + critical i x)*F x,?_,?_⟩
    · intro x m
      simp only [iterate_succ_apply',quad]
      exact (show AnalyticAt ℂ (fun y ↦ ((quad y)^[i] (g y))^2+y) x from
        ((k _ m).pow _).add analyticAt_id)
    · exact fun x m ↦ ((k _ m).add ((critical_entire _).analyticAt x)).mul (f x m)
    intro x
    rw [iterate_succ_apply',critical_eq,iterate_succ_apply',quad,quad,← critical_eq,
      add_sub_add_right_eq_sub,sq_sub_sq,mul_assoc,d]

end Twice

end
end MandelbrotArea.Periods.Surgery
