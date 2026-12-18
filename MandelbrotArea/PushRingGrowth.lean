module

public import MandelbrotArea.PushRingGap
public import MandelbrotArea.PushRingLevels
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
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
# Any fixed multiplier in the relative-return test suffices
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public theorem required_growth (s : InfiniteReturns c) (p : 0 < L) (f : ¬ Ample c) (A : ℝ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L → ∀ B, 0 < B → clearance c n B →
      A * B^5 < (depth (n+1):ℝ)^8*((n:ℝ)+1)^12 * ‖critical n c‖ := by
  obtain ⟨i,h⟩ := exists_nat_gt (2^76*A)
  obtain ⟨j,r⟩ := Renorm.Recurrence.recurrent s (show 0 < (3:ℝ)/4^i by positivity)
  rw [lt_div_iff₀ (by positivity)] at r
  filter_upwards [gap_obstruction s p f,eventually_ge_atTop i,eventually_gt_atTop j]
    with n t v w l B b u
  have a : load c B i ≤ 1 := by
    linarith only [load_bound s u b v,b,r,mul_le_mul_of_nonneg_right (u j w)
      (by positivity : (0:ℝ) ≤ 4^i)]
  have e : 2^76*A ≤ ((i:ℝ)+1)^2 := by nlinarith only [h,Nat.cast_nonneg (α:=ℝ) i,sq_nonneg (i:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ B^5),t l B b u i v a]

public theorem bounded_ratio (s : InfiniteReturns c) (p : 0 < L)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ ∃ B, 0 < B ∧ clearance c n B ∧
      (depth (n+1):ℝ)^8*((n:ℝ)+1)^12 * ‖critical n c‖ ≤ A * B^5) : Ample c := by
  by_contra f
  obtain ⟨n,⟨y,B,b,u,v⟩,t⟩ := (h.and_eventually (required_growth s p f A)).exists
  exact (t y B b u).not_ge v

open Renorm.RealBounds
variable {d : ℝ}

public theorem bounded_real_ratio (h : ∃ᶠ q in atTop, HasLevel d q ∧
    ∃ B, 0 < B ∧ (∀ i, 0 < i → i < q → B ≤ |Q d i|) ∧
      (depth q:ℝ)^8*(q:ℝ)^12*|Q d q| ≤ A * B^5) :
    InfiniteReturns d ∧ (d:ℂ) ∈ exceptional ∧ Ample d := by
  have a : UnboundedLevels d := h.mono (fun _ v ↦ v.1)
  refine ⟨a.infinite,a.infinite.exceptional_mem,bounded_ratio (A:=A) a.infinite
    (by norm_num : (0:ℝ) < 172/3) (frequently_atTop.mpr ?_)⟩
  intro j
  obtain ⟨q,b,t,B,p,u,w⟩ := frequently_atTop.mp h (j+1)
  have r : Row d q := ⟨a,Or.inr t⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  refine ⟨n,by omega,r.multiplier.2.le,B,p,?_,?_⟩
  · intro i l
    rw [crit_Q,Complex.norm_real,Real.norm_eq_abs]
    exact u (i+1) (by omega) (by omega)
  rw [crit_Q,Complex.norm_real,Real.norm_eq_abs]
  push_cast at w
  exact w

end Rings

end
end MandelbrotArea.Periods.Pushforward
