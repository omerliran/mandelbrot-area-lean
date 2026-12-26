module

public import MandelbrotArea.PrimaryLiftContract
public import MandelbrotArea.PrimaryLiftSame
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Independence of the projected class in a centered disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {F : ℂ ≃ₜ ℂ}
  {α : I → ℂ} {R B : I → ℂ ≃ₜ ℂ}

/-- If the only label inside a chart centered at zero is zero itself,
any two pushes supported there give the same projected class. -/
public theorem push_projection (b₀ : DiskMap ψ D) (o : ψ 0 = 0)
    (only_zero : ∀ ⦃z⦄, z ∈ labels m c → z ∈ D → z = (0:ℂ))
    (a : Push m c D P) (d : Push m c D Q)
    (g : Horizontal (labels m c) (projectPath c P η)) :
    Same (labels m c) (projectPath c P η) (projectPath c Q η) := by
  let R := P.symm.trans Q
  have e (z : ℂ) : R (P z) = Q z := by simp [R]
  have zero : R 0 = 0 := by
    simpa only [a.value,d.value] using e ((quad c)^[m+1] 0)
  obtain ⟨A,k,i,p⟩ := a.support
  obtain ⟨B,l,j,q⟩ := d.support
  have fix (z : ℂ) (v : z ∉ A ∪ B) : R z = z := by
    simpa only [p z (fun w => v (Or.inl w)),q z (fun w => v (Or.inr w))] using e z
  obtain ⟨F,t,u,v,w⟩ := contract_supported b₀ o zero (k.union l) (union_subset i j) fix
  have rigid (r : I) (z : ℂ) (y : z ∈ labels m c ∨ F (r,z) ∈ labels m c) :
      F (r,z) = z := by
    by_cases b' : z ∈ D
    · have hz : z = 0 := by
        rcases y with y|y
        · exact only_zero y b'
        exact (w r).2.2.1 z b' (only_zero y ((w r).1 z b'))
      rw [hz,(w r).2.1]
    exact (w r).2.2.2 z b'
  let γ := projectPath c P η
  refine same_square (fun z => F (z.1,γ z.2))
    (t.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))
    (fun r => u (γ r)) (fun r => (v (γ r)).trans (e _))
    (fun r => rigid r _ (Or.inl g.1)) (fun r => rigid r _ (Or.inl g.2.1)) ?_
  intro z s₀ s₁ y
  rw [rigid z.1 (γ z.2) (Or.inr y)] at y
  exact g.2.2.2.2 z.2 s₀ s₁ y

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
