module

public import MandelbrotArea.SurgeryTwiceDifference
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
# Removing the apparent pole of the complementary branch at a center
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

public lemma quotient (l : i ≤ p) (h : Schottky.clear c R p) (b : Pull c R i g) :
    ∃ F, AnalyticOnNhd ℂ F (ball c R) ∧
      ∀ x ∈ ball c R, critical p x = F x*(g x-x) := by
  rcases l.eq_or_lt with e|e
  · subst i
    obtain ⟨F,k,t⟩ := (difference b.ana p).2
    refine ⟨fun x ↦ -F x,fun x m ↦ (k x m).neg,?_⟩
    intro x a
    rw [neg_mul,← t,b.ends x a,zero_sub,neg_neg]
  have v (x) (m : x ∈ ball c R) : g x-x ≠ 0 := sub_ne_zero.mpr (b.ne h e x m)
  exact ⟨fun x ↦ critical p x/(g x-x),fun x m ↦ ((critical_entire _).analyticAt x).div
    ((b.ana x m).sub analyticAt_id) (v x m),fun x m ↦ div_mul_cancel₀ _ (v x m) |>.symm⟩

public theorem ratio (l : i ≤ p) (h : Schottky.clear c R p) (b : Pull c R i g) :
    ∃ F, AnalyticOnNhd ℂ F (ball c R) ∧
      (∀ x ∈ ball c R, F x*(g x-x) = g x-critical (p+1) x) ∧
      (∀ x ∈ ball c R, F x = 1 ↔ critical p x = 0) ∧
      (∀ x ∈ ball c R, F x = 0 → critical (p+1+i) x = 0) := by
  obtain ⟨f,k,t⟩ := quotient l h b
  let F := fun x ↦ 1 - f x * critical p x
  have w (x) (m : x ∈ ball c R) : F x*(g x-x) = g x-critical (p+1) x := by
    unfold F
    rw [critical_eq (p+1),iterate_succ_apply',quad,← critical_eq,t x m]
    ring
  refine ⟨F,fun x m ↦ analyticAt_const.sub ((k x m).mul ((critical_entire _).analyticAt x)),w,?_,?_⟩
  · intro x m
    unfold F
    rw [sub_eq_self,mul_eq_zero]
    exact ⟨fun v ↦ v.elim (fun j ↦ by rw [t x m,j,zero_mul]) id,Or.inr⟩
  intro x m y
  have z := w x m
  rw [y,zero_mul] at z
  rw [critical_eq,add_comm,iterate_add_apply,← critical_eq,← sub_eq_zero.mp z.symm]
  exact b.ends x m

end Twice

end
end MandelbrotArea.Periods.Surgery
