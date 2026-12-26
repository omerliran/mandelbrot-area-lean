module

public import MandelbrotArea.WindowTransferSquare
public import MandelbrotArea.WindowTransferWind
public import MandelbrotArea.WindowTransferFactorOrder
public import MandelbrotArea.WindowTransferLiftDefs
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
# Multiplicities in finite windows with boundary logarithms
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

/-- The boundary of D admits a logarithm of the indicated ratio.
The indices count turns of the return of period m+1, starting at zero. -/
@[expose] public def RatioLog (m j i : ℕ) (D : Set ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g (frontier D) ∧ ∀ x ∈ frontier D,
    Complex.exp (g x) = ((mark m j).eval x - (mark m i).eval x)/(mark m j).eval x

/-- Input from an open window through c of length n. There are no
hypotheses about numbers of zeros, center locations, or diameters. -/
public structure Window (m n : ℕ) (c : ℂ) (D : Set ℂ) (L δ : ℝ) : Prop where
  mem : c ∈ D
  op : IsOpen D
  conn : IsPreconnected D
  bd : Bornology.IsBounded D
  marked : ∀ x ∈ D, Marked m x
  paths : Carry m D
  single : ∀ j < n, ∀ x ∈ D, Single m j x
  bounded : ∀ x ∈ D, ∀ j ≤ n, ‖(mark m j).eval x‖ ≤ L
  last : ∀ i < n, ∀ x ∈ frontier D, δ ≤ ‖(mark m n).eval x - (mark m i).eval x‖
  initial : ∀ j, 2 ≤ j → j ≤ n → RatioLog m j 1 D
  finalLog : ∀ i < n, i*2 ≤ n → RatioLog m n i D

public lemma RatioLog.roots (op : IsOpen D) (bd : Bornology.IsBounded D)
    (mem : c ∈ D) (u : RatioLog m j i D) :
    mark m j - mark m i ≠ 0 ∧
    (inside D (mark m j - mark m i)).card = (inside D (mark m j)).card := by
  obtain ⟨g,w,e⟩ := u
  have ne : D ≠ univ := fun h => bd.isCompact_closure.ne_univ (by rw [h,closure_univ])
  obtain ⟨x,h⟩ := nonempty_frontier_iff.mpr ⟨⟨c,mem⟩,ne⟩
  have z (y : ℂ) (u : y ∈ frontier D) :
      Complex.exp (g y) = (mark m j - mark m i).eval y / (mark m j).eval y := by
    rw [e y u,eval_sub]
  have v (y : ℂ) (u : y ∈ frontier D) :
      (mark m j - mark m i).eval y ≠ 0 ∧ (mark m j).eval y ≠ 0 := by
    have d := Complex.exp_ne_zero (g y)
    rw [z y u] at d
    exact ⟨fun a => d (by rw [a,zero_div]),fun a => d (by rw [a,div_zero])⟩
  have r : mark m j - mark m i ≠ 0 := fun a => (v x h).1 (by rw [a,eval_zero])
  have q : mark m j ≠ 0 := fun a => (v x h).2 (by rw [a,eval_zero])
  exact ⟨r,count_eq op bd r q (fun y b => (v y b).1) (fun y b => (v y b).2) w z⟩

namespace Window
variable (u : Window m n c D L δ)
include u

/-- Exact multiplicity of each mark inside the selected parameter domain. -/
public theorem doubling (l : j + 1 ≤ n) :
    (inside D (mark m (j+1))).card = 2^j * (inside D (mark m 1)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨e,h⟩ := RatioLog.roots u.op u.bd u.mem (u.initial (j+1+1) (by omega) l)
    have a := inside_order (D := D) (k := 2) e (mark_succ_ne m j)
      (fun x hx => double_order (u.marked x hx) (u.single (j+1) l x hx))
    rw [← h,a,ih (by omega),pow_succ]
    ring

/-- The count is independent of the earlier time in the first half. -/
public theorem count (p : i < n) (q : i*2 ≤ n) :
    mark m n - mark m i ≠ 0 ∧
    (inside D (mark m n - mark m i)).card = 2^(n-1) * (inside D (mark m 1)).card := by
  obtain ⟨v,w⟩ := RatioLog.roots u.op u.bd u.mem (u.finalLog i p q)
  have r := u.doubling (j := n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at r
  exact ⟨v,w.trans r⟩

end Window

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
