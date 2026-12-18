module

public import MandelbrotArea.RimReturnStripRoom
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
# Parameter-independent padding and comparison at zero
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

public lemma far (p : 0 < i) (u : i < q) (d : 0 < x) (h : 3*x^2 ≤ 4*(z.re-t)) :
    ¬ band t z i ⊆ Ioo (-x) x := by
  obtain ⟨L,R,b,k⟩ := r.first_window
  intro a
  apply b.alone (i+1) (by omega) u (by omega)
  intro y v
  obtain ⟨w,g,rfl⟩ := r.onto p u v
  have l := b.low
  rw [r.start_left.1] at l
  have e := sq_lt_sq.mpr ((abs_lt.mpr (a g)).trans_eq (abs_of_pos d).symm)
  change L < w^2+t ∧ w^2+t < R
  constructor <;> linarith only [h,k,e,l,sq_nonneg w]

public theorem symmetric (a : |Q t q| < x) (b : 3*x^2 ≤ 4*(z.re-t)) :
    Window t q z q (-x) x := by
  have m : band t z q ⊆ Ioo (-x) x :=
    fun _ h ↦ abs_lt.mp ((r.final_bound h).trans_lt a)
  rw [band,Icc_subset_Ioo_iff (ordered _ _ _)] at m
  exact ⟨m.1,m.2,fun j p l e ↦ r.far p (lt_of_le_of_ne l e) ((abs_nonneg _).trans_lt a) b⟩

public theorem padded :
    Window t q z q (-(23/20*|Q t q|)) (23/20*|Q t q|) := by
  have h := abs_pos.mpr r.track.nonzero
  exact r.symmetric (by linarith only [h]) (by nlinarith only [r.lower,sq_nonneg |Q t q|])

public lemma control (p : 0 < i) (u : i ≤ q) (b : Window t q z i A B)
    (f : x = A ∨ x = B) :
    Controls (realWeight t z i * |z.re-t|) (realMark t z i) (Q t i) x := by
  induction i,p using Nat.le_induction generalizing A B x with
  | base =>
    simpa only [realWeight,Nat.sub_self,orbit,norm_one,one_mul,realMark,iterate_zero_apply,
      show Q t 1=t by simp [Q,quad]] using Controls.base z.re t x
  | succ i p ih =>
    obtain ⟨L,R,k,g⟩ := b.pull r p u
    obtain ⟨y,hy,rfl⟩ : ∃ y, (y = L ∨ y = R) ∧ x = realMap t y := by
      rcases f with rfl|rfl <;> rcases g with ⟨_,d,e⟩|⟨_,d,e⟩
      · exact ⟨L,Or.inl rfl,d⟩
      · exact ⟨R,Or.inr rfl,d⟩
      · exact ⟨R,Or.inr rfl,e⟩
      · exact ⟨L,Or.inl rfl,e⟩
    have a := k.inside (endpoints t z i).1
    have d := k.inside (endpoints t z i).2
    rw [mem_Ioo] at a d
    rw [r.shadow.weight p u,mul_assoc,r.shadow.next p u,Q_next]
    apply (ih (Nat.le_of_succ_le u) k hy).branch t
    rcases g with ⟨n,_,_⟩|⟨n,_,_⟩
    · exact Or.inl ⟨by linarith,by linarith,by rcases hy with rfl|rfl <;> linarith⟩
    exact Or.inr ⟨by linarith,by linarith,by rcases hy with rfl|rfl <;> linarith⟩

end Strip

end Inverse

end
end MandelbrotArea.Rigidity.Segment
