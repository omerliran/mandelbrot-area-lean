module

public import MandelbrotArea.StringOverlap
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Selecting separated centers with at least two thirds of the total square sum
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

open Recurrence

public lemma choose_late {f : ℕ → ℝ} {C : ℕ → ℕ → Prop}
    (d : ∀ j ∈ I, ∀ J ⊆ I, (∀ i ∈ J, i < j) → (∀ i ∈ J, C i j) →
      2 * (∑ i ∈ J, f i) ≤ f j) :
    ∃ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, i < j → ¬C i j) ∧
      2 * (∑ i ∈ I, f i) ≤ 3 * (∑ i ∈ J, f i) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
  rcases I.eq_empty_or_nonempty with e|v
  · subst I
    exact ⟨∅,by simp⟩
  let j := I.max' v
  let L := I.erase j
  let P i := C i j
  let T := L.filter fun i ↦ ¬ P i
  have l : L ⊆ I := Finset.erase_subset _ _
  have t : T ⊆ L := Finset.filter_subset _ _
  have g : T ⊆ I := t.trans l
  have m : j ∈ I := I.max'_mem v
  have b (i) (a : i ∈ L) : i < j := lt_of_le_of_ne (I.le_max' i (l a))
    (Finset.mem_erase.mp a).1
  obtain ⟨J,e,y,w⟩ := ih T (ssubset_of_subset_of_ssubset t (Finset.erase_ssubset m))
    (fun k u S r ↦ d k (g u) S (r.trans g))
  have r : (L.filter P) ⊆ L := Finset.filter_subset _ _
  have z := d j m _ (r.trans l) (fun _ a ↦ b _ (r a)) (fun _ a ↦ (Finset.mem_filter.mp a).2)
  refine ⟨insert j J,Finset.insert_subset m (e.trans g),?_,?_⟩
  · intro i a k u h
    rcases Finset.mem_insert.mp a with rfl|a <;> rcases Finset.mem_insert.mp u with rfl|u
    · exact (lt_irrefl _ h).elim
    · exact ((b _ (t (e u))).not_ge h.le).elim
    · exact (Finset.mem_filter.mp (e a)).2
    · exact y i a k u h
  · have x : j ∉ J := fun a ↦ (b _ (t (e a))).false
    rw [Finset.sum_insert x,← Finset.sum_erase_add I f m]
    have p : ∑ i ∈ L.filter P, f i + ∑ i ∈ T, f i = ∑ i ∈ L, f i :=
      Finset.sum_filter_add_sum_filter_not L P f
    change 2*((∑ i ∈ L, f i) + f j) ≤ _
    linarith only [p,w,z]

public theorem StringOfDisks.select (h : StringOfDisks c n G)
    (q : clearance c n (scale G n)) (b : ∀ i ∈ I, i < n) :
    ∃ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, i < j → ¬contact G i j) ∧
      2 * (∑ i ∈ I, scale G i ^ 2) ≤ 3 * (∑ i ∈ J, scale G i ^ 2) :=
  choose_late (fun j m _ _ ↦ h.overlap q (b j m).le)

end
end MandelbrotArea.Rigidity.Moving
