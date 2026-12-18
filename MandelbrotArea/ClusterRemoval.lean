module

public import MandelbrotArea.ClusterFactors
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous removal of zeros of the orbit derivative

We patch two analytic quotients. Their denominators have disjoint zero
sets by the bijection between centers and components.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


public theorem remove (s : c ∉ attracting) (n : ℕ) (I : Finset (↑components)) :
    ∃ g : ℂ → ℂ, (∀ x, AnalyticAt ℂ g x) ∧
      (∀ x, dyn x n = block c n I x * g x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨fun x ↦ dyn x n,fun x ↦ dyn_analytic x n,fun x ↦ by simp [block]⟩
  | @insert H I t ih =>
    obtain ⟨f,u,e⟩ := ih
    obtain ⟨h,v,b,_⟩ := one_factor s H n
    let g := fun x ↦ if x = (central H).val then h x / block c n I x
      else f x / piece c n H x
    have y (x) (w : block c n I x ≠ 0) : h x / block c n I x = g x := by
      unfold g
      split
      · rfl
      next r =>
        rw [div_eq_div_iff w (piece_ne s r _),mul_comm _ (piece _ _ _ _),
          ← b,mul_comm _ (block _ _ _ _),← e]
    refine ⟨g,fun x ↦ ?_,fun x ↦ ?_⟩
    · by_cases a : x = (central H).val
      · subst x
        have r := block_off s t n
        refine ((v _).div (block_analytic _ _ _ _) r).congr ?_
        filter_upwards [(block_analytic c n I _).continuousAt.eventually_ne r] with z hz
        exact y z hz
      refine ((u _).div (piece_analytic _ _ _ _) (piece_ne s a n)).congr ?_
      filter_upwards [eventually_ne_nhds a] with z hz
      exact (ite_eq_right hz).symm
    rw [block,Finset.prod_insert t]
    change dyn x n = piece c n H x * block c n I x * g x
    by_cases a : x = (central H).val
    · subst x
      rw [← y _ (block_off s t _),mul_assoc,mul_div_cancel₀ _ (block_off s t _),← b]
    rw [show g x = f x / piece c n H x by simp only [g,ite_eq_right a],mul_comm _ (block _ _ _ _),
      mul_assoc,mul_div_cancel₀ _ (piece_ne s a n),← e]

public lemma remainder (s : c ∉ attracting) [DecidableEq (↑components)] (t : H ∉ I)
    (u : ∀ x, AnalyticAt ℂ g x) (e : ∀ x, dyn x n = block c n (insert H I) x * g x) :
    ‖block c n I (central H)‖ * ‖g (central H)‖ =
      (dist c (central H).val * jac H)^(n/period H) * ‖dyn (central H) (n%period H)‖ := by
  obtain ⟨h,v,b,a⟩ := one_factor s H n
  rw [← a,← norm_mul]
  apply congrArg norm
  apply tendsto_nhds_unique_of_eventuallyEq
    (((block_analytic c n I _).mul (u _)).continuousAt.continuousWithinAt
      (s:={(central H).val}ᶜ))
    ((v _).continuousAt.continuousWithinAt (s:={(central H).val}ᶜ))
  filter_upwards [self_mem_nhdsWithin] with x hx
  apply mul_left_cancel₀ (piece_ne s (show x ≠ (central H).val from hx) n)
  have r := (e x).symm.trans (b x)
  rw [block,Finset.prod_insert t,mul_assoc] at r
  exact r

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
