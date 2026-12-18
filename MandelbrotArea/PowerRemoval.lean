module

public import MandelbrotArea.PowerLocal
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounded differences of polar sums

We will only have separate local bounds at a finite number of points.
They suffice because the difference is holomorphic off this finite set.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Bornology
variable {S : Set ℂ} {Z : Finset ℂ}

public lemma eventually_off (d : S.Finite) (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, z ∉ S := by
  have t : ∀ᶠ z in 𝓝 a, z ∉ S \ {a} :=
    (d.sdiff).isClosed.isOpen_compl.eventually_mem (fun v ↦ v.2 rfl)
  filter_upwards [self_mem_nhdsWithin,t.filter_mono nhdsWithin_le_nhds] with z h k m
  exact k ⟨m,h⟩

public lemma bounded_removable (h : ∀ᶠ z in 𝓝[≠] a, AnalyticAt ℂ f z)
    {B : ℝ} (b : ∀ᶠ z in 𝓝[≠] a, ‖f z‖ ≤ B) :
    Removable (fun v ↦ f (a+v)) := by
  let U := {z | z ≠ a → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ B}
  have t : U ∈ 𝓝 a := eventually_nhdsWithin_iff.mp (h.and b)
  have e : DifferentiableOn ℂ f (U \ {a}) :=
    fun _ m ↦ (m.1 m.2).1.differentiableAt.differentiableWithinAt
  have l : BddAbove (norm ∘ f '' (U \ {a})) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,m,rfl⟩
    exact (m.1 m.2).2
  let g := update f a (limUnder (𝓝[≠] a) f)
  have r : AnalyticAt ℂ g a :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove t e l).analyticAt t
  refine ⟨fun v ↦ g (a+v),r.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero a),?_⟩
  filter_upwards [self_mem_nhdsWithin] with v u
  exact (update_of_ne (show a+v ≠ a by simpa using (show v ≠ 0 from u)) _ _).symm

public theorem bounded_liouville (d : S.Finite) (o : ∀ z ∉ S, AnalyticAt ℂ f z)
    (l : ∀ a, ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖f z‖ ≤ B)
    (p : Tendsto f (cobounded ℂ) (𝓝 0)) (v : c ∉ S) : f c = 0 := by
  apply removable_zero (S:=d.toFinset) _ _ p (by simpa using v)
  · intro z b
    exact o z (by simpa using b)
  intro a _
  obtain ⟨B,b⟩ := l a
  exact bounded_removable ((eventually_off d a).mono o) b

@[expose] public def polarSum (n : ℕ) (Z : Finset ℂ) (c : ℂ) :=
  ∑ a ∈ Z, polar (n+1) (numerator (n+1) a) (c-a)

public lemma polarSum_analytic (a : c ∉ Z) (n : ℕ) :
    AnalyticAt ℂ (polarSum n Z) c := by
  apply Finset.analyticAt_fun_sum
  intro z t
  have v := sub_ne_zero.mpr (show c ≠ z from fun e ↦ a (e ▸ t))
  exact (polar_analytic (n+1) _ v).comp_of_eq
    (show AnalyticAt ℂ (fun u ↦ u-z) c from analyticAt_id.fun_sub analyticAt_const) rfl

public lemma polarSum_bound (a : c ∉ Z) (n : ℕ) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 c, ‖polarSum n Z z‖ ≤ B := by
  exact ⟨‖polarSum n Z c‖+1,((polarSum_analytic a n).continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one _))).mono (fun _ h ↦ le_of_lt h)⟩

public lemma polarSum_zero (n : ℕ) (Z : Finset ℂ) :
    Tendsto (polarSum n Z) (cobounded ℂ) (𝓝 0) := by
  unfold polarSum
  simpa using! tendsto_finsetSum (a:=fun _ ↦ (0:ℂ)) Z
    (fun a _ ↦ tail_zero (residue_limit (numerator_analytic (n+1) a) n a))

end
end MandelbrotArea.Periods.Susceptibility
