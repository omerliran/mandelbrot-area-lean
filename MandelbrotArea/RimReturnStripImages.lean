module

public import MandelbrotArea.RimReturnStrip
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
# Images and endpoint order of the marked intervals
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

public lemma corners (p : 0 < i) (l : i < q) :
    (left t z (i+1) = realMap t (left t z i) ∧
     right t z (i+1) = realMap t (right t z i)) ∨
    (left t z (i+1) = realMap t (right t z i) ∧
     right t z (i+1) = realMap t (left t z i)) := by
  rw [left,right,r.shadow.next p l,Q_next,show Q t i^2+t = realMap t (Q t i) from rfl]
  have e := le_total (Q t i) (realMark t z i)
  have b := le_total (realMap t (Q t i)) (realMap t (realMark t z i))
  rcases e with e|e <;> rcases b with b|b <;>
    simp [left,right,e,b]

public lemma range (p : 0 < i) (l : i < q) :
    band t z (i+1) = uIcc (realMap t (left t z i)) (realMap t (right t z i)) := by
  rw [band]
  have e := ordered t z (i+1)
  rcases r.corners p l with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at e ⊢
    exact (uIcc_of_le e).symm
  rw [a,b] at e ⊢
  exact (uIcc_of_ge e).symm

public lemma maps (p : 0 < i) (l : i < q) :
    MapsTo (realMap t) (band t z i) (band t z (i+1)) := by
  intro x hx
  obtain ⟨a,b⟩ := mem_Icc.mp hx
  rw [r.range p l]
  rcases r.signs p l with h|h
  · exact mem_uIcc_of_le (add_le_add_left (pow_le_pow_left₀ h.le a _) _)
      (add_le_add_left (pow_le_pow_left₀ (h.le.trans a) b _) _)
  rw [uIcc_comm]
  have u : (right t z i)^2 ≤ x^2 := by nlinarith
  have v : x^2 ≤ (left t z i)^2 := by nlinarith
  exact mem_uIcc_of_le (add_le_add_left u _) (add_le_add_left v _)

public lemma onto (p : 0 < i) (l : i < q) :
    band t z (i+1) ⊆ realMap t '' band t z i := by
  rw [r.range p l,band,← uIcc_of_le (ordered t z i)]
  exact intermediate_value_uIcc (show Continuous (realMap t) from
    (continuous_id.pow 2).add continuous_const).continuousOn

public lemma strict (p : 0 < i) (l : i ≤ q) : left t z i < right t z i := by
  apply lt_of_le_of_ne (ordered _ _ _)
  intro e
  have u : Q t i = realMark t z i := by
    have b : span t z i = 0 := sub_eq_zero.mpr e.symm
    rwa [span_eq,abs_eq_zero,sub_eq_zero] at b
  have v (k) (b : i ≤ k) (d : k ≤ q) : Q t k = realMark t z k := by
    induction k,b using Nat.le_induction with
    | base => exact u
    | succ k h ih => rw [Q_next,r.shadow.next (by omega) d,ih (by omega)];rfl
  exact r.track.nonzero ((v q l le_rfl).trans r.ends)

public lemma iterates (p : 0 < i) (k : ℕ) (l : i+k ≤ q) :
    MapsTo (realMap t)^[k] (band t z i) (band t z (i+k)) := by
  induction k with
  | zero => exact mapsTo_id _
  | succ k ih =>
    rw [iterate_succ']
    exact (r.maps (show 0 < i+k by omega) l).comp (ih (by omega))

end Strip

end Inverse

end
end MandelbrotArea.Rigidity.Segment
