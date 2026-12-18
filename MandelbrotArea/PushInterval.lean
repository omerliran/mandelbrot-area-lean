module

public import MandelbrotArea.PushChebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Applying the endpoint polynomial to a real critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence Renorm.RealBounds
open Polynomial.Chebyshev

namespace Interval
variable {d : ℝ}

@[expose] public def filterPoly (c : ℂ) (B : ℝ) (k : ℕ) (z : ℂ) :=
  testValue k ((edge B:ℂ) - (z-c)/2) / testValue k (edge B)

public lemma filter_bound (p : 0 < B) (l : B ≤ 2) (m : ‖c‖ ≤ 2)
    (k : ℕ) (u : z ∈ closedBand) : ‖filterPoly c B k z‖ ≤ 11^k := by
  have a : ‖(edge B:ℂ) - (z-c)/2‖ ≤ 5 := by
    apply (norm_sub_le _ _).trans
    obtain ⟨b,t,_⟩ := limits p l
    rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ edge B),norm_div,Complex.norm_two]
    linarith [norm_sub_le z c,show ‖z‖ ≤ 4 from u.2]
  rw [filterPoly,norm_div]
  exact (div_le_self (norm_nonneg _) (edge_value p k).1).trans (cost a k)

public lemma separation (m : (d:ℂ) ∈ M) (p : 0 < B) (l : B ≤ 2)
    (t : clearance (d:ℂ) n B) (k : ℕ) (i : ℕ) (a : 0 < i) (b : i < n) :
    ‖filterPoly d B k (critical i d)‖ ≤ 2/(1+B)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have v := t j (by omega)
  have w := critical_bound m j
  rw [crit_Q,Complex.norm_real,Real.norm_eq_abs] at v w
  have e : critical (j+1) (d:ℂ) - d = (Q d (j+1):ℂ)^2 := by
    change (critical j (d:ℂ))^2+d-d = _
    rw [add_sub_cancel_right,crit_Q]
  rw [filterPoly,norm_div,e,div_le_div_iff₀ (zero_lt_one.trans_le (edge_value p k).1)
    (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) (inside p l k v w)).trans (edge_value p k).2

public theorem peak (m : (d:ℂ) ∈ M) (p : 0 < B) (l : B ≤ 2)
    (t : clearance (d:ℂ) n B) (k : ℕ) :
    Peak d n (filterPoly d B k) (11^k) (2/(1+B)^k) := by
  refine ⟨?_,?_,one_le_pow₀ (by norm_num),fun _ ↦ filter_bound p l
    (show ‖(d:ℂ)‖ ≤ 2 from critical_bound m 0) k,by positivity,separation m p l t k⟩
  · unfold filterPoly testValue
    exact ((T ℂ k).differentiable.comp
      (differentiable_const _ |>.sub ((differentiable_id.sub (differentiable_const _)).div_const _))).div_const _
  · rw [filterPoly,sub_self,zero_div,sub_zero,div_self]
    exact norm_pos_iff.mp (zero_lt_one.trans_le (edge_value p k).1)

end Interval

end
end MandelbrotArea.Periods.Pushforward
