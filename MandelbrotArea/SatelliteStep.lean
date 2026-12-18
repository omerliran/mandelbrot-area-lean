module

public import MandelbrotArea.FrequentDisks
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Successive scales for near-root satellite attachments

The angle separation and the exact derivative identity together
make the next scale small compared with the current radius times
speed. No upper bound on the period ratio is needed.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open Arc
variable {U V : ↑components} {k : ℕ} {R : ℂ → ℂ} {b : ℂ} {r : ℝ}

public lemma powers (t : ‖b‖ = 1) (i : ℕ) : ‖b^i-1‖ ≤ i*‖b-1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have v := norm_add_le (b^i*(b-1)) (b^i-1)
    rw [show b^i*(b-1)+(b^i-1)=b^(i+1)-1 by ring,norm_mul,norm_pow,t,one_pow] at v
    push_cast
    linarith

public lemma angle_separation (l : 1 < k) (u : ‖b‖ = 1) (p : IsPrimitiveRoot b k) :
    1 ≤ (k:ℝ)*dist b 1 := by
  have ne : b ≠ 1 := by
    intro y
    have h := (p.pow_eq_one_iff_dvd 1).mp (by rw [y,one_pow])
    exact l.not_ge (Nat.le_of_dvd one_pos h)
  have t := geom_sum_mul b k
  rw [p.pow_eq_one,sub_self] at t
  have z := (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr ne)
  have e : ‖∑ i ∈ Finset.range k, (b^i-1)‖ ≤ ∑ _i ∈ Finset.range k, (k:ℝ)*dist b 1 := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [dist_eq_norm]
    exact (powers u i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (Finset.mem_range.mp hi).le) (norm_nonneg _))
  rw [Finset.sum_sub_distrib,z,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    zero_sub,norm_neg,Complex.norm_natCast,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
  have v : (0:ℝ) < k := by exact_mod_cast zero_lt_one.trans l
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact e) v

public structure Step (U V : ↑components) (r : ℝ) : Prop where
  disk : RegularArc U 1 r
  attaches : ∃ b k R, Contact U V b k R ∧ dist b 1 ≤ r/4

@[expose] public def rootPoint (U : ↑components) := extended U 1
@[expose] public def reach (U : ↑components) (r : ℝ) := r*speed U 1

namespace Step
variable (s : Step U V r)
include s

public lemma longer : period U < period V := by
  obtain ⟨b,k,R,h,_⟩ := s.attaches
  rw [h.periods]
  exact lt_mul_of_one_lt_right (period_pos U) h.many

public lemma pos : 0 < reach U r := mul_pos s.disk.pos s.disk.regular

public lemma shift : dist (rootPoint U) (rootPoint V) ≤ reach U r/2 := by
  obtain ⟨b,k,R,h,v⟩ := s.attaches
  rw [rootPoint,rootPoint,← h.root,dist_comm]
  exact (s.disk.offset (mem_ball.mpr (v.trans_lt (by linarith [s.disk.pos])))).trans
    (by unfold reach; linarith [mul_le_mul_of_nonneg_left v s.disk.regular.le])

public lemma next : speed V 1 ≤ reach U r/4 := by
  obtain ⟨b,k,R,h,v⟩ := s.attaches
  have a := angle_separation h.many h.unit h.primitive
  have l : (2:ℝ) ≤ k := by exact_mod_cast h.many
  have n : 1 ≤ k*(r/4) := a.trans (mul_le_mul_of_nonneg_left v (by positivity))
  have y : speed V 1 * (k:ℝ)^2 = speed U b := h.speed
  have w := s.disk.upper b (mem_ball.mpr (v.trans_lt (by linarith [s.disk.pos])))
  have t : 2 ≤ (k:ℝ)^2 * (r/4) := by
    rw [sq,mul_assoc]
    exact l.trans (le_mul_of_one_le_right (by positivity) n)
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^2 by positivity)
  rw [y]
  unfold reach
  linarith [mul_le_mul_of_nonneg_left t s.disk.regular.le]

public lemma contract {d : ℝ} (l : d ≤ 1) : reach V d ≤ reach U r/4 :=
  (mul_le_of_le_one_left (norm_nonneg _) l).trans s.next

end Step

end NeutralCycle

end
end MandelbrotArea.Periods
