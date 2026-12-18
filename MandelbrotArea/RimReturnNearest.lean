module

public import MandelbrotArea.RimReturnRiccatiCoverage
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
# A competing point on an invariant real interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {m x y : ℝ}

public structure Nearest (t : ℝ) (q : ℕ) (m : ℝ) : Prop where
  source : ∃ i, 0 < i ∧ i < q ∧ ∃ x ∈ tile t q i, m = |x|
  least : ∀ i, 0 < i → i < q → ∀ x ∈ tile t q i, m ≤ |x|

public lemma nearest (t : ℝ) (p : 1 < q) : ∃ m, Nearest t q m := by
  have a (i : ℕ) : ∃ x ∈ tile t q i, IsMinOn abs (tile t q i) x :=
    isCompact_Icc.exists_isMinOn ⟨_,in_first t q i⟩ continuous_abs.continuousOn
  choose x h b using a
  obtain ⟨i,e,u⟩ := Finset.exists_min_image (Finset.Ico 1 q) (fun i ↦ |x i|)
    ⟨1,Finset.mem_Ico.mpr ⟨le_rfl,p⟩⟩
  obtain ⟨l,g⟩ := Finset.mem_Ico.mp e
  exact ⟨_,⟨i,l,g,_,h i,rfl⟩,fun j a d y k ↦
    (u j (Finset.mem_Ico.mpr ⟨a,d⟩)).trans (b j k)⟩

public lemma central_image (r : Track t q) :
    MapsTo (realMap t) (tile t q q) (tile t q 1) := by
  intro x hx
  have b := inside_far hx
  rw [r.close] at b
  rw [tile,start_lo,start_hi]
  exact ⟨by unfold realMap;linarith [sq_nonneg x],add_le_add_left (sq_le_sq.mpr b) _⟩

public lemma returns (r : Track t q) (p : 0 < i) (l : i ≤ q) :
    MapsTo (realMap t)^[q] (tile t q i) (tile t q i) := by
  have a := r.iterates p (q-i) (by omega)
  rw [Nat.add_sub_of_le l] at a
  have d := r.iterates one_pos (i-1) (by omega)
  rw [show 1+(i-1)=i by omega] at d
  have e := d.comp ((central_image r).comp a)
  rw [← iterate_succ',← iterate_add,show i-1+(q-i+1)=q by omega] at e
  exact e

public lemma away (r : Track t q) (p : 0 < i) (l : i < q) (v : x ∈ tile t q i) :
    |Q t q| < |x| := by
  rcases r.sides p l with a|a
  · exact (a.trans_le v.1).trans_le (le_abs_self _)
  exact lt_abs.mpr (Or.inr (by linarith [v.2]))

public lemma Nearest.gap (v : Nearest t q m) (r : Track t q) : |Q t q| < m := by
  obtain ⟨i,p,l,x,h,rfl⟩ := v.source
  exact away r p l h

public lemma Nearest.far (v : Nearest t q m) (p : 0 < i) (l : i < q) :
    m ≤ far t q i := (v.least i p l _ (in_first _ _ _)).trans (le_max_left _ _)

public theorem Nearest.omission (v : Nearest t q m) (r : Track t q) :
    m ≤ |(realMap t)^[q-1] (m^2+t)| := by
  obtain ⟨i,p,l,x,h,rfl⟩ := v.source
  have a := v.least i p l _ (returns r p l.le h)
  rw [← Nat.sub_add_cancel r.pos,iterate_succ_apply] at a
  rw [sq_abs]
  exact a

end Inverse

end
end MandelbrotArea.Rigidity.Segment
