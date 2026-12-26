module

public import MandelbrotArea.ReturnFrameClosed
public import MandelbrotArea.ReturnFrameOpen
public import MandelbrotArea.ReturnFrameShadow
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
# Canonical parameter windows and a finite extension test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

/-- A canonical choice of parameter window from the strict tests. -/
@[expose] public def patch (b : Sizes) (m : ℕ) (c : ℂ) (n : ℕ) : Set ℂ :=
  connectedComponentIn (admits b m n) c

public lemma patch_open : IsOpen (patch b m c n) := (open_admits b m n).connectedComponentIn

public lemma patch_sub : patch b m c n ⊆ admits b m n := connectedComponentIn_subset _ _

public lemma patch_mono (p : j ≤ n) : patch b m c n ⊆ patch b m c j :=
  connectedComponentIn_mono _ (admits_mono p)

public lemma patch_bounded : Bornology.IsBounded (patch b m c n) := by
  refine (isBounded_ball (x := (0 : ℂ)) (r := 4)).subset ?_
  intro x l
  obtain ⟨_,_,h⟩ := patch_sub l
  exact mem_ball_zero_iff.mpr h.param

public lemma patch_weak (h : x ∈ closure (patch b m c n)) :
    ∃ ψ φ, Weak b m n x ψ φ := closure_admits (closure_mono patch_sub h)

public lemma patch_frontier (h : c ∈ admits b m n) (l : x ∈ frontier (patch b m c n)) :
    x ∉ admits b m n := by
  rw [patch_open.frontier_eq] at l
  intro v
  have p : IsPreconnected (patch b m c n) := isPreconnected_connectedComponentIn
  have w : c ∈ patch b m c n := mem_connectedComponentIn h
  have a : IsPreconnected (closure (patch b m c n) ∩ admits b m n) :=
    p.subset_closure (subset_inter subset_closure patch_sub) inter_subset_left
  exact l.2 (a.subset_connectedComponentIn ⟨subset_closure w,h⟩ inter_subset_right ⟨l.1,v⟩)

/-- If a boundary witness retains the orbit through J extra iterates,
then it can be replaced by a strict witness at the original depth.
The replacement is allowed to change both disks. -/
@[expose] public def Recovery (b : Sizes) (m n J : ℕ) (c : ℂ) : Prop :=
  ∀ x ∈ frontier (patch b m c n), ∀ ψ φ, Weak b m n x ψ φ →
    (∀ j ≤ n+J, (mark m j).eval x ∈ ψ '' disk) → x ∈ admits b m n

public lemma Recovery.exits {J : ℕ} (u : Recovery b m n J c) (h : c ∈ admits b m n)
    (v : x ∈ frontier (patch b m c n)) (p : Weak b m n x ψ φ) : Exits m n J x ψ := by
  by_contra! bad
  apply patch_frontier h v
  apply u x v ψ φ p
  intro j r
  rcases lt_or_ge j n with l|l
  · exact image_mono b.inner_disk (p.early j l)
  by_contra t
  exact bad ⟨j-n,by omega,by rwa [Nat.add_sub_of_le l]⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
