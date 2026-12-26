module

public import MandelbrotArea.CommonReturnHull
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
/-!
# Uniform separation on the common entire hull
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U W K H A B S T : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ} {b : Sizes} {ι : Type*} {u : Ultrafilter ι}
  {P Q R : ι → ℂ → ℂ} {X : ι → ℂ} {M J : ι → ℕ}

open Envelope

/-- Each escaped point in the common hull has a separating entire
test, with one uniform bound for all possible times of first exit. -/
public theorem Along.tested (l : Along u R f E) (t : Along u R g U)
    (a : Model f E V) (b : Model g U W) (d : ∀ i, Differentiable ℂ (R i)) :
    Tested (filled f E) (solid (filled f E ∪ filled g U)) := by
  let H := solid (filled f E ∪ filled g U)
  have hs : filled f E ⊆ H := subset_union_left.trans (Envelope.subset _)
  have ht : filled g U ⊆ H := subset_union_right.trans (Envelope.subset _)
  have cp : IsCompact H := Envelope.compact (a.compact.union b.compact)
  obtain ⟨B,p,v⟩ := Envelope.uniform (A := filled f E) cp (cp.diff a.quad.open_source)
    (fun _ w y => w.2 (a.hull_inside y))
  refine ⟨a.compact,hs,(B+1)^2,by nlinarith,univ,isOpen_univ,subset_univ _,?_⟩
  intro x _ hx nx
  obtain ⟨n,r,w⟩ := a.exit nx
  have y := l.hull_image t a b d hx w
  obtain ⟨F,k,small,bd,lg⟩ := v _ ⟨y,r⟩
  have h₁ := l.upper a k.continuous (L := 4/3) (fun z q => (small z q).trans_lt (by norm_num)) n
  have h₂ := t.upper b k.continuous (L := B+1) (fun z q => (bd z (ht q)).trans_lt
    (by linarith)) n
  have limit := k.continuous.continuousAt.tendsto.comp
    (l.iterate n w (tendsto_const_nhds (x := x)))
  obtain ⟨i,m,j,r⟩ := (h₁.and (h₂.and (limit.norm.eventually (lt_mem_nhds lg)))).exists
  let G := F ∘ (R i)^[n]
  have g' : Differentiable ℂ G := k.comp ((d i).iterate n)
  have major : ∀ z ∈ filled f E ∪ filled g U, ‖G z‖ ≤ B+1 := by
    intro z hz
    exact hz.elim (fun s => (m z s).trans (by linarith)) (j z)
  have p' : 0 ≤ B+1 := by linarith
  refine ⟨fun z => (G z)^2/2,(g'.pow 2).div_const 2,?_,?_,?_⟩
  · intro z q
    have eq : ‖G z‖ ≤ 4/3 := m z q
    rw [norm_div,norm_pow,Complex.norm_two]
    nlinarith [norm_nonneg (G z)]
  · intro z q
    have eq := q _ g' _ p' major
    rw [norm_div,norm_pow,Complex.norm_two]
    nlinarith [norm_nonneg (G z)]
  have eq : 2 < ‖G x‖ := r
  rw [norm_div,norm_pow,Complex.norm_two]
  nlinarith

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
