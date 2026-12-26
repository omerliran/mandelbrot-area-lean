module

public import MandelbrotArea.NestedLiftDomain
public import MandelbrotArea.NestedLiftPaths
public import MandelbrotArea.NestedLiftSegments
public import MandelbrotArea.NestedLiftClear
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Injectivity of the lifted inclusion of nested exteriors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {U V K L : Set ℂ}
  {f g F P C : ℂ → ℂ} {x y z : ℂ} {γ β : I → ℂ} {H : I × I → ℂ}
  {A : I × ℂ → ℂ}

/-- Project a contraction, clear its trace relative to the loop
and lift the resulting square in the original exterior. -/
public theorem NestedEnds.inj [Fintype Idx] (h : NestedEnds B D)
    (f₀ : Raises D.proj B.proj disk F) : InjOn F disk := by
  intro x a y b e
  obtain ⟨γ,c,m,g,r⟩ := disk_path a b
  have eq : (F ∘ γ) 0 = (F ∘ γ) 1 := by simp only [comp_apply,g,r,e]
  obtain ⟨H,w,u,d,l,p,q⟩ := disk_path_contract
    (f₀.analytic.continuousOn.comp_continuous c m) (fun t => f₀.into (m t)) eq
  have v := D.cover.analytic.continuousOn.comp_continuous w u
  have n := B.cover.analytic.continuousOn.comp_continuous c m
  have miss : Disjoint (range (D.proj ∘ H)) B.marks := by
    rw [h.marks]
    exact D.avoids_marks.mono_left (range_subset_iff.mpr (fun t => D.cover.into (u t)))
  obtain ⟨A,s⟩ := B.clear_trace h.apart (isCompact_range v) miss (isCompact_range n)
    (range_subset_iff.mpr (fun t => B.cover.into (m t)))
  let R : I × I → ℂ := fun t => A (1,D.proj (H t))
  have fix (t : I) : A (1,D.proj (F (γ t))) = B.proj (γ t) := by
    rw [f₀.over _ (m t)]
    exact s.fixed 1 _ (mem_range_self (f := B.proj ∘ γ) t)
  have res : γ 1 = (fun _ : I => γ 0) 1 := by
    apply B.cover.same_end B.domain c continuous_const m (fun _ => m 0)
      (H := R) (s.cont.comp (continuous_const.prodMk v))
      (fun t => s.finish _ (mem_range_self (f := D.proj ∘ H) t))
    · intro t
      simp only [R,d,comp_apply,fix]
    · intro t
      simp only [R,l,comp_apply,fix]
    · intro t
      simp only [R,p,comp_apply,fix]
    · intro t
      simp only [R,q,comp_apply,fix]
      rw [r,g]
      exact (f₀.over _ a).symm.trans ((congrArg D.proj e).trans (f₀.over _ b))
    · rfl
  exact g.symm.trans (res.symm.trans r)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
