module

public import MandelbrotArea.RimReturnStripImages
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
# Separation and a shortest marked interval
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

public lemma final_bound (p : x ∈ band t z q) : |x| ≤ |Q t q| := by
  rw [band,left,right,r.ends] at p
  rw [abs_le]
  refine ⟨le_trans (le_min ?_ ?_) p.1,le_trans p.2 (max_le ?_ ?_)⟩
  · linarith [neg_le_abs (Q t q)]
  · exact neg_nonpos.mpr (abs_nonneg _)
  · exact le_abs_self _
  exact abs_nonneg _

public lemma central (p : 0 < i) (l : i < q) : Disjoint (band t z i) (band t z q) := by
  rw [disjoint_left]
  intro x a b
  have c := abs_le.mp (r.final_bound b)
  rcases r.sides p l with u|u
  · exact (u.trans_le a.1).not_ge c.2
  exact (a.2.trans_lt u).not_ge c.1

public lemma separate (p : 0 < i) (k : i < j) (l : j ≤ q) :
    Disjoint (band t z i) (band t z j) := by
  rw [disjoint_left]
  intro x hx hy
  have a := r.iterates p (q-j) (by omega) hx
  have b := r.iterates (show 0 < j by omega) (q-j) (by omega) hy
  rw [Nat.add_sub_of_le l] at b
  exact disjoint_left.mp (r.central (by omega) (by omega : i+(q-j) < q)) a b

public lemma separated (p : 0 < i) (l : i ≤ q) (u : 0 < j) (v : j ≤ q) (e : i ≠ j) :
    right t z i < left t z j ∨ right t z j < left t z i := by
  have d : Disjoint (band t z i) (band t z j) := by
    rcases lt_or_gt_of_ne e with a|a
    · exact r.separate p a v
    exact (r.separate u a l).symm
  by_contra! h
  exact (disjoint_left.mp d) (a := max (left t z i) (left t z j))
    ⟨le_max_left _ _,max_le (ordered _ _ _) h.1⟩
    ⟨le_max_right _ _,max_le h.2 (ordered _ _ _)⟩

public lemma first_earlier (p : 1 < i) (l : i ≤ q) : right t z 1 < left t z i := by
  have h : t ≤ left t z i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [left,Q_next,r.shadow.next (by omega) l,realMap]
    exact le_min (by linarith [sq_nonneg (Q t j)]) (by linarith [sq_nonneg (realMark t z j)])
  exact (r.separated (by decide) r.track.pos (by omega) l p.ne).resolve_right (by
    rw [r.start_left.1]
    exact not_lt.mpr (h.trans (ordered t z i)))

public lemma shortest : ∃ s, 0 < s ∧ s ≤ q ∧
    ∀ j, 0 < j → j ≤ q → span t z s ≤ span t z j := by
  obtain ⟨s,h,m⟩ := Finset.exists_min_image (Finset.Icc 1 q) (span t z)
    ⟨q,Finset.mem_Icc.mpr ⟨r.track.pos,le_rfl⟩⟩
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp h
  exact ⟨s,a,b,fun j u v ↦ m j (Finset.mem_Icc.mpr ⟨u,v⟩)⟩

end Strip

end Inverse

end
end MandelbrotArea.Rigidity.Segment
