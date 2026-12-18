module

public import MandelbrotArea.RadialSumAccumulation
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# No analytic relation among finitely many distinct shifted statistics
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J A : ι → ℕ} {I : Set ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (ι → ℝ) → E}

/-- Profiles obtained by choosing a single new prime give enough accumulation
to free one more coordinate by one-variable analytic uniqueness. -/
public theorem propagate (j : Injective J) (i : IsPreconnected I)
    (a : ∀ p : ℕ, 0 < p → value p ∈ I)
    (h : ∀ x : ι → ℝ, (∀ k, x k ∈ I) → ∀ k, AnalyticOnNhd ℝ
      (fun t ↦ F (Function.update x k t)) I)
    (u : ∀ A, Attained J A → F (fun k ↦ value (A k)) = 0)
    (z : ι → ℝ) (v : ∀ k, z k ∈ I) (S : Finset ι) :
    ∀ A, Attained J A → F (fun k ↦ if k ∈ S then z k else value (A k)) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro A b
    simpa using u A b
  | @insert k S e r =>
    intro A b
    let x (l : ι) := if l ∈ S then z l else value (A l)
    have m (l) : x l ∈ I := by
      unfold x
      split
      · exact v _
      · exact a _ (b.pos l)
    choose Q y q using Nat.exists_infinite_primes
    have t : Tendsto Q atTop atTop := tendsto_atTop_mono y tendsto_id
    have c : ∀ᶠ n in atTop, ∀ l, J l < Q n :=
      eventually_all.mpr fun l ↦ t.eventually (eventually_gt_atTop _)
    have d : ∀ᶠ n in atTop, ∀ l, A l < Q n :=
      eventually_all.mpr fun l ↦ t.eventually (eventually_gt_atTop _)
    have f : ∃ᶠ y in 𝓝[≠] (value (A k)), F (Function.update x k y) = 0 := by
      apply (vary_prime (b.pos k) t q).frequently
      apply Eventually.frequently
      filter_upwards [c,d] with n l p
      have B := enlarge b k j (q n) l p
      refine (congrArg F ?_).trans (r _ B)
      funext i
      by_cases g : i = k
      · subst i
        simp [e]
      · simp [Function.update_of_ne g,x]
    have w := (h x m k).eqOn_zero_of_preconnected_of_frequently_eq_zero i (a _ (b.pos _)) f
    refine (congrArg F ?_).trans (w (v k))
    funext l
    by_cases g : l = k
    · subst l; simp
    · simp [x,g]

/-- A continuous observation of finitely many distinct shifts, analytic in each
coordinate, cannot tend to zero unless it vanishes on the entire product. -/
public theorem rigidity (j : Injective J) (i : IsPreconnected I)
    (a : ∀ p : ℕ, 0 < p → value p ∈ I)
    (c : ∀ x : ι → ℝ, (∀ k, x k ∈ I) → ContinuousAt F x)
    (h : ∀ x : ι → ℝ, (∀ k, x k ∈ I) → ∀ k, AnalyticOnNhd ℝ
      (fun t ↦ F (Function.update x k t)) I)
    (t : Tendsto (fun n ↦ F (fun k ↦ difference (n + J k))) atTop (𝓝 0)) :
    ∀ z : ι → ℝ, (∀ k, z k ∈ I) → F z = 0 := by
  have u (A : ι → ℕ) (b : Attained J A) : F (fun k ↦ value (A k)) = 0 := by
    obtain ⟨M,v,l⟩ := b.limit
    exact tendsto_nhds_unique ((c _ (fun k ↦ a _ (b.pos k))).tendsto.comp l) (t.comp v)
  intro z v
  simpa using propagate j i a h u z v Finset.univ _ (simple J)

public theorem analytic_rigidity (j : Injective J) (h : AnalyticOnNhd ℝ F univ)
    (t : Tendsto (fun n ↦ F (fun k ↦ difference (n + J k))) atTop (𝓝 0)) : F = 0 := by
  have c (x : ι → ℝ) (_ : ∀ k, x k ∈ (univ : Set ℝ)) := (h x (mem_univ _)).continuousAt
  have l (x : ι → ℝ) (_ : ∀ k, x k ∈ (univ : Set ℝ)) (k : ι) :
      AnalyticOnNhd ℝ (fun y ↦ F (Function.update x k y)) univ := by
    intro a _
    apply (h _ (mem_univ _)).comp
    rw [analyticAt_pi_iff]
    intro i
    by_cases d : i = k
    · subst i
      simp only [Function.update_self]
      exact analyticAt_id
    · simp only [Function.update_of_ne d]
      exact analyticAt_const
  exact funext fun z ↦ rigidity j isPreconnected_univ (fun _ _ ↦ mem_univ _) c l t z
    (fun _ ↦ mem_univ _)

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
