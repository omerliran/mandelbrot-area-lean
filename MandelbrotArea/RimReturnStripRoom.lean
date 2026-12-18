module

public import MandelbrotArea.RimReturnStripPull
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Cross-ratio room around the first marked interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

namespace Strip
variable {A B L R x y : ℝ} (r : Strip t q z)
include r

public lemma pull_room (p : 0 < i) (l : i < q) (w : Window t q z i L R)
    (g : RealBounds.Lifts t L R A B) (a : Room A (left t z (i+1)) (right t z (i+1)) B) :
    Room L (left t z i) (right t z i) R := by
  have u := r.strict p l.le
  have v := r.strict (Nat.succ_pos _) l
  rcases g with ⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩
  · have b := increasing t (k.trans w.low.le) u
    rcases r.corners p l with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f] at a
      exact a.pull k w.low u w.high
    rw [e,f] at v
    exact False.elim (b.asymm v)
  · have b := decreasing t (w.high.le.trans k) u
    rcases r.corners p l with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f] at v
      exact False.elim (b.asymm v)
    rw [e,f] at a
    exact a.pull_flip k w.low u w.high

public lemma propagate (p : 0 < i) (u : i ≤ q) (b : Window t q z i A B)
    (v : Room A (left t z i) (right t z i) B) :
    ∃ L R, Window t q z 1 L R ∧ Room L (left t z 1) (right t z 1) R := by
  induction i,p using Nat.le_induction generalizing A B with
  | base => exact ⟨_,_,b,v⟩
  | succ i p ih =>
    obtain ⟨L,R,d,h⟩ := b.pull r p u
    exact ih (Nat.le_of_succ_le u) d (r.pull_room p u d h v)

public lemma first_window : ∃ L R, Window t q z 1 L R ∧ z.re-t ≤ 3*(R-z.re) := by
  obtain ⟨s,p,l,m⟩ := r.shortest
  let w := span t z s
  have wp : 0 < w := sub_pos.mpr (r.strict p l)
  have b : Window t q z s (left t z s-w) (right t z s+w) := by
    refine ⟨by linarith,by linarith,fun j a v k h ↦ ?_⟩
    rw [band,Icc_subset_Ioo_iff (ordered t z j)] at h
    have d : w ≤ right t z j-left t z j := m j a v
    rcases r.separated p l a v k.symm with e|e <;> linarith
  have o : Room (left t z s-w) (left t z s) (right t z s) (right t z s+w) := by
    unfold Room w span
    linarith
  obtain ⟨L,R,a,v⟩ := r.propagate p l b o
  have e := v.margin a.low (r.strict (by decide) r.track.pos) a.high
  rw [r.start_left.1,r.start_left.2] at e
  exact ⟨L,R,a,e⟩

end Strip

end Inverse

end
end MandelbrotArea.Rigidity.Segment
