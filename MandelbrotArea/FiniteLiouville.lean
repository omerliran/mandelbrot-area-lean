module

public import MandelbrotArea.PolarInfinity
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
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing finitely many singularities before applying Liouville's theorem
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Bornology
variable {S : Finset ℂ}

public lemma removable_zero
    (d : ∀ z ∉ S, AnalyticAt ℂ f z)
    (t : ∀ z ∈ S, Removable fun u ↦ f (z+u))
    (p : Tendsto f (cobounded ℂ) (𝓝 0)) (b : c ∉ S) : f c = 0 := by
  classical
  choose h y l using t
  let F := fun z ↦ if m : z ∈ S then h z m 0 else f z
  have u (z : ℂ) (m : z ∉ S) : F z = f z := dite_eq_right m
  have a : Differentiable ℂ F := by
    intro z
    suffices AnalyticAt ℂ F z from this.differentiableAt
    by_cases m : z ∈ S
    · have q : AnalyticAt ℂ (fun w ↦ h z m (w-z)) z :=
        (y z m).comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self z)
      apply q.congr
      have j : Tendsto (fun w ↦ w-z) (𝓝 z) (𝓝 0) := by
        simpa using ((continuousAt_id (x:=z)).tendsto.sub_const z)
      have e := eventually_nhdsWithin_iff.mp (l z m)
      have x : ∀ᶠ w in 𝓝 z, w ∉ S.erase z :=
        (S.erase z).finite_toSet.isClosed.isOpen_compl.eventually_mem (Finset.notMem_erase _ _)
      filter_upwards [x,j.eventually e] with w k r
      by_cases v : w=z
      · subst w
        rw [sub_self,show F z = _ from dite_eq_left m]
      rw [u w (fun i ↦ k (Finset.mem_erase.mpr ⟨v,i⟩)),← r (sub_ne_zero.mpr v),
        add_sub_cancel]
    apply (d _ m).congr
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.eventually_mem m] with w k using (u w k).symm
  have x : Tendsto F (cocompact ℂ) (𝓝 0) := by
    rw [← cobounded_eq_cocompact]
    apply p.congr'
    filter_upwards [(eventually_all_finset S).mpr (fun z _ ↦ far z)] with w k
    exact (u w (fun t ↦ k w t rfl)).symm
  rw [← u c b]
  exact a.apply_eq_of_tendsto_cocompact c x

end
end MandelbrotArea.Periods.Susceptibility
