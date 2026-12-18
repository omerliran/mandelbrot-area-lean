module

public import MandelbrotArea.RadialSumRigidity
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
# No nonlinear analytic recurrence with polynomial dependence on the index
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : (ι → ℝ) → E} {G : ℕ → (ι → ℝ) → E}

/-- It suffices for a real analytic function to vanish on the attained profiles. -/
public theorem profile_uniqueness (j : Injective J) (h : AnalyticOnNhd ℝ F univ)
    (u : ∀ A, Attained J A → F (fun k ↦ value (A k)) = 0) : F = 0 := by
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
  funext z
  simpa using propagate j isPreconnected_univ (fun _ _ ↦ mem_univ _) l u z
    (fun _ ↦ mem_univ _) Finset.univ _ (simple J)

public theorem top_coefficient (j : Injective J)
    (h : ∀ i ≤ d, AnalyticOnNhd ℝ (G i) univ)
    (t : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (d+1),
      (n:ℝ)^i • G i (fun k ↦ difference (n + J k))) atTop (𝓝 0)) : G d = 0 := by
  apply profile_uniqueness j (h d le_rfl)
  intro A a
  obtain ⟨M,v,l⟩ := a.limit
  let z := fun k ↦ value (A k)
  have y := (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp v
  have u : Tendsto (fun n ↦ ∑ i ∈ Finset.range (d+1),
      ((M n:ℝ)⁻¹)^(d-i) • G i (fun k ↦ difference (M n + J k)))
      atTop (𝓝 (∑ i ∈ Finset.range (d+1), (0:ℝ)^(d-i) • G i z)) :=
    tendsto_finsetSum _ fun i e ↦ (y.pow _).smul
      ((h i (Nat.le_of_lt_succ (Finset.mem_range.mp e)) _ (mem_univ _)).continuousAt.tendsto.comp l)
  have b : (∑ i ∈ Finset.range (d+1), (0:ℝ)^(d-i) • G i z) = G d z := by
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
    · rw [Nat.sub_self,pow_zero,one_smul]
    · intro i e n
      have g := Finset.mem_range.mp e
      rw [zero_pow (by omega),zero_smul]
  rw [b] at u
  have e := (y.pow d).smul (t.comp v)
  rw [smul_zero] at e
  refine tendsto_nhds_unique u (e.congr' ?_)
  filter_upwards [v.eventually (eventually_gt_atTop 0)] with n p
  simp only [Function.comp_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i b ↦ ?_)
  rw [inv_pow_sub₀ (by exact_mod_cast p.ne' : (M n:ℝ) ≠ 0)
    (Nat.le_of_lt_succ (Finset.mem_range.mp b)),smul_smul,inv_pow]

/-- Any asymptotically vanishing relation that is real analytic in the
shifted statistics and polynomial in the index has all coefficients zero. -/
public theorem no_analytic_recurrence (j : Injective J)
    (h : ∀ i ≤ d, AnalyticOnNhd ℝ (G i) univ)
    (t : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (d+1),
      (n:ℝ)^i • G i (fun k ↦ difference (n + J k))) atTop (𝓝 0)) :
    ∀ i ≤ d, G i = 0 := by
  induction d with
  | zero =>
    intro i e
    rw [Nat.eq_zero_of_le_zero e]
    exact top_coefficient j h t
  | succ d u =>
    have g := top_coefficient j h t
    simp only [Finset.sum_range_succ _ (d+1),g,Pi.zero_apply,smul_zero,add_zero] at t
    intro i e
    rcases eq_or_lt_of_le e with rfl|b
    · exact g
    exact u (fun i a ↦ h _ (Nat.le_succ_of_le a)) t _ (Nat.le_of_lt_succ b)

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
