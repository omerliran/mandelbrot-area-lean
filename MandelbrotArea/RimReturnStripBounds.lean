module

public import MandelbrotArea.RimReturnStripFar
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
# Two-sided comparison with the distance between orbit endpoints
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

/-- Both comparisons use a fixed margin of 3/20. -/
public lemma compare {x y d : ℝ} (p : 0 < x) (m : |y| ≤ x) (u : 0 ≤ d)
    (g : ∀ z, z = -(23/20*x) ∨ z = 23/20*x → Controls d 0 y z) :
    |y| ≤ 2*d ∧ d ≤ 8*|y| := by
  obtain ⟨z,a,b,e,f⟩ : ∃ z, (z = -(23/20*x) ∨ z = 23/20*x) ∧
      (-z = -(23/20*x) ∨ -z = 23/20*x) ∧ 0 ≤ (0-y)*(y-z) ∧ 0 ≤ (y-0)*(0- -z) := by
    rcases le_total 0 y with h|h
    · refine ⟨23/20*x,Or.inr rfl,Or.inl rfl,?_,?_⟩
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(abs_le.mp m).2])
      exact mul_nonneg (by linarith) (by linarith)
    refine ⟨-(23/20*x),Or.inl rfl,Or.inr (neg_neg _),?_,?_⟩
    · exact mul_nonneg (by linarith) (by linarith [(abs_le.mp m).1])
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h := (g z a).1 e
  have j := (g (-z) b).2 f
  have k : |z| = 23/20*x := by rcases a with rfl|rfl <;> norm_num [abs_of_pos p]
  rw [zero_sub,zero_sub,abs_neg,abs_neg,k] at h
  rw [zero_sub,zero_sub,abs_neg,abs_neg,abs_neg,k] at j
  have v : |y- -z| ≤ 43/20*x := by
    have d := abs_sub y (-z)
    rw [abs_neg,k] at d
    linarith
  have w : 3/20*x ≤ |y-z| := by
    have d := abs_sub (y-z) y
    rw [show y-z-y= -z by ring,abs_neg,k] at d
    linarith
  constructor <;> apply le_of_mul_le_mul_right _ p
  · linarith only [j,mul_le_mul_of_nonneg_left v u,mul_nonneg u p.le]
  linarith only [h,mul_le_mul_of_nonneg_left w u,mul_nonneg (abs_nonneg y) p.le]

public theorem Strip.closeness (r : Strip t q z) :
    |Q t q| ≤ 2*(realWeight t z q * |z.re-t|) ∧
      realWeight t z q * |z.re-t| ≤ 8*|Q t q| := by
  refine compare (abs_pos.mpr r.track.nonzero) le_rfl (by unfold realWeight;positivity) ?_
  intro x hx
  have e := r.control r.track.pos le_rfl r.padded hx
  rwa [r.ends] at e

public theorem crossing (r : Track t q) (s : Shadow t q z) (e : t ≤ z.re)
    (b : z.re-t ≤ |Q t q|^2) :
    0 ∈ tile t q q := by
  have p := r.pos
  have v : ∀ i, 0 < i → i ≤ q → realMark t z i ∈ tile t q i := by
    intro i l h
    induction i,l using Nat.le_induction with
    | base =>
      rw [tile,start_lo,start_hi,realMark,Nat.sub_self,iterate_zero_apply]
      rw [sq_abs] at b
      exact ⟨e,by linarith only [b]⟩
    | succ i l ih =>
      rw [s.next l h]
      exact r.step l h (ih (by omega))
  have y := v q p le_rfl
  rwa [realMark,s.ends,Complex.zero_re] at y

end Inverse

end
end MandelbrotArea.Rigidity.Segment
