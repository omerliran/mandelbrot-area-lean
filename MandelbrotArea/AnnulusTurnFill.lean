module

public import MandelbrotArea.AnnulusTurnClear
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
# Free homotopies that only avoid the center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U K : Set ℂ}
  {f g F P C : ℂ → ℂ} {h s t p r : ℝ} {x y z : ℂ}
  {γ β : I → ℂ} {H : I × I → ℂ}

/-- Push a compact homotopy off the whole disk, fixing the two
exterior loops, before applying the covering-space comparison. -/
public theorem Layout.OneTurn.clear (a : S.OneTurn i γ)
    (k : IsOpen U) (m : S.island i ⊆ U) (v : U \ S.island i ⊆ S.region)
    (c : Continuous H) (w : ∀ b, H b ∈ U ∧ H b ≠ S.chart i 0)
    (p : ∀ u, H (0,u) = γ u) (q : ∀ u, H (1,u) = β u)
    (e : ∀ t, H (t,1) = H (t,0)) (d : ∀ t, β t ∈ S.region) :
    S.OneTurn i β := by
  have c₀ : Continuous γ := (c.comp (continuous_const.prodMk continuous_id')).congr p
  have c₁ : Continuous β := (c.comp (continuous_const.prodMk continuous_id')).congr q
  have j : Disjoint (S.island i) (range γ ∪ range β) := by
    obtain ⟨L,-,r,g,-⟩ := a
    refine (S.misses i).mono_right (union_subset ?_ ?_)
    · rintro _ ⟨u,rfl⟩
      rw [← g]
      exact S.strip_in i (r u)
    · rintro _ ⟨u,rfl⟩
      exact d u
  have n : S.chart i 0 ∉ range H := by
    rintro ⟨t,l⟩
    exact (w t).2 l
  obtain ⟨F,b,x,y,z⟩ := (S.closedChart i).clear k m
    ((isCompact_range c₀).union (isCompact_range c₁)) j (isCompact_range c) n
  refine a.transport (b.comp c) (fun l => v ⟨y (w l).1,z _ (mem_range_self l)⟩)
    (fun u => ?_) (fun u => ?_) (fun t => by simp only [comp_apply,e t])
  · rw [comp_apply,p]
    exact x (.inl (mem_range_self u))
  · rw [comp_apply,q]
    exact x (.inr (mem_range_self u))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
