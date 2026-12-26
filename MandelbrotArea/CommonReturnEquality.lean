module

public import MandelbrotArea.CommonReturnJoint
public import MandelbrotArea.CommonReturnShared
public import MandelbrotArea.CommonReturnIsolate
public import MandelbrotArea.CommonReturnLifts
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
# Equality of the central filled sets of two limiting return germs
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

/-- The common part is isolated in the first filled set. Complete
invariance and the uniform lifts force it to be the whole set. -/
public theorem Model.subset_of_joint (a : Model f E V) (b : Model g U W)
    (k : EqOn f g (E ∩ U)) (p : IsPreconnected (filled f E ∩ filled g U)) :
    filled f E ⊆ filled g U := by
  let L := filled f E ∩ filled g U
  have compact : IsCompact L := a.compact.inter b.compact
  have maps : MapsTo f L L := by
    intro x h
    exact ⟨a.forward h.1,by rw [k ⟨a.inside h.1,b.inside h.2⟩]; exact b.forward h.2⟩
  obtain ⟨r,u,t⟩ := compact.exists_cthickening_subset_open b.quad.open_source
    (inter_subset_right.trans b.inside)
  let A := cthickening r L
  have l : L ⊆ interior A := (self_subset_thickening u _).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  have sub : L ⊆ filled f A := fun _ q n => interior_subset (l (maps.iterate n q))
  have back : filled f E ∩ filled f A ⊆ L := by
    rintro x ⟨y,h⟩
    have same (n : ℕ) : g^[n] x = f^[n] x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply',iterate_succ_apply',ih,k ⟨y n,t (h n)⟩]
    exact ⟨y,fun n => (same n).symm ▸ t (h n)⟩
  have zero : (0:ℂ) ∈ L := ⟨a.critical,b.critical⟩
  have t : filled f E ⊆ filled f A := by
    refine local_isolated a.compact a.connected.2 (a.quad.analytic.continuousOn.mono a.inside)
      a.forward isClosed_cthickening (back.trans l) ⟨0,a.critical,sub zero⟩ ?_ ?_
    · intro z h v
      exact sub ⟨h,a.common_back b k p z h (back ⟨a.forward h,v⟩).2⟩
    intro z h v
    exact a.lifts compact inter_subset_left (maps zero) maps h (fun w => v (sub w))
  exact fun _ y => (back ⟨y,t y⟩).2

/-- Two normalized frames at the same sequence of parameters give the
same limiting filled set, even when the return periods tend to infinity. -/
public theorem Along.same (l : Along u R f E) (t : Along u R g U)
    (a : Model f E V) (b : Model g U W) (d : ∀ i, Differentiable ℂ (R i)) :
    filled f E = filled g U :=
  Subset.antisymm (a.subset_of_joint b (l.agree t) (l.joint t a b d))
    (b.subset_of_joint a (t.agree l) (t.joint l b a d))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
