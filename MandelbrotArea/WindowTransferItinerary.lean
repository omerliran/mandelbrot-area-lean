module

public import MandelbrotArea.WindowTransferCount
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
# Deriving the finite multiplicity hypotheses from return disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

/-- A genuine degree-two return with the critical itinerary in its
source. Only the stated number of returns is assumed. Both U and V
are in the original dynamical plane. -/
public structure Itinerary (m n : ℕ) (x : ℂ) (U V : Set ℂ) (L : ℝ) : Prop where
  degree : QuadraticLike ((quad x)^[m+1]) U V
  tower : ∀ i j : ℕ, 0 < i → i < j → j ≤ m →
    Disjoint ((quad x)^[i] '' U) ((quad x)^[j] '' U)
  outside : ∀ i : ℕ, 0 < i → i ≤ m → Disjoint ((quad x)^[i] '' U) V
  visits : ∀ j ≤ n, ((quad x)^[m+1])^[j] 0 ∈ U
  bound : ∀ z ∈ U, ‖dyn x m * z‖ ≤ L

namespace Itinerary
variable {U : Set ℂ} (h : Itinerary m n x U V L)
include h

public lemma before (i : ℕ) (p : i < m) : critical i x ∉ V := by
  apply Set.disjoint_left.mp (h.outside (i+1) (by omega) p)
  exact ⟨0,h.degree.critical_mem,(eval_critical (i+1) x).symm.trans (eval_succ i x)⟩

public lemma marked : Marked m x := by
  have inner := h.degree.inside (subset_closure h.degree.critical_mem)
  refine ⟨fun i p e => h.before _ p (e.symm ▸ inner),?_⟩
  intro i j u p b
  rcases p.lt_or_eq with v|rfl
  · have e (i) : critical i x ∈ (quad x)^[i+1] '' U :=
      ⟨0,h.degree.critical_mem,(eval_critical (i+1) x).symm.trans (eval_succ i x)⟩
    exact disjoint_left.mp (h.tower (i+1) (j+1) (by omega) (by omega) v) (e i) (b.symm ▸ e j)
  apply h.before i u
  rw [b,← eval_succ,eval_critical]
  exact h.degree.maps h.degree.critical_mem

public lemma single (p : j ≤ n) : Single m j x := by
  intro e
  apply h.degree.critical_fiber (h.visits j p)
  rwa [← eval_critical,eval_succ]

public lemma bounded (p : j ≤ n) : ‖(mark m j).eval x‖ ≤ L := by
  rw [eval_mark]
  exact h.bound _ (h.visits j p)

end Itinerary

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
