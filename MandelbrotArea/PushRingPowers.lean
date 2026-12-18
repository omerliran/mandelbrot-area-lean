module

public import MandelbrotArea.PushRingWeights
public import MandelbrotArea.OptimalMass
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
# Uniform powers in the test for repeated visits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

open Optimal

public theorem burden_le (s : InfiniteReturns c) (e : Control c t) (n : ℕ) :
    burden c n ≤ (depth (n+1):ℝ)^8 * ((n:ℝ)+1)^(6+2*t) * ‖critical n c‖ := by
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have b := pow_le_pow_left₀ (weights_pos _ _).le (e.mass (no_short s n)) 2
  refine (mul_le_mul_of_nonneg_left b (by positivity :
    0 ≤ (depth (n+1):ℝ)^8 * ((n:ℝ)+1)^4)).trans_eq ?_
  rw [mul_assoc,← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast ((n:ℝ)+1) 4,
    ← Real.rpow_add (by positivity),
    show (↑(4:ℕ):ℝ)+(t+1)*↑(2:ℕ) = 6+2*t by push_cast;ring]

public theorem power_coverage (s : InfiniteReturns c) (e : Control c t) (p : 0 < L)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ ∃ B, 0 < B ∧ clearance c n B ∧
      (depth (n+1):ℝ)^8 * ((n:ℝ)+1)^(6+2*t) * ‖critical n c‖ ≤ A * B^5) : Ample c := by
  apply weight_coverage (A:=A) s p
  apply h.mono
  rintro n ⟨l,B,b,u,v⟩
  exact ⟨l,B,b,u,(burden_le s e n).trans v⟩

public theorem complex_coverage (s : InfiniteReturns c) (p : 0 < L)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ ∃ B, 0 < B ∧ clearance c n B ∧
      (depth (n+1):ℝ)^8 * ((n:ℝ)+1)^(6+2*exponent) * ‖critical n c‖ ≤ A * B^5) : Ample c :=
  power_coverage s (complex_control _) p h

open Renorm.RealBounds
variable {d : ℝ}

public theorem real_coverage (h : ∃ᶠ q in atTop, HasLevel d q ∧
    ∃ B, 0 < B ∧ (∀ i, 0 < i → i < q → B ≤ |Q d i|) ∧
      (depth q:ℝ)^8*(q:ℝ)^(134/13:ℝ)*|Q d q| ≤ A * B^5) :
    InfiniteReturns d ∧ (d:ℂ) ∈ exceptional ∧ Ample d := by
  have a : UnboundedLevels d := h.mono (fun _ v ↦ v.1)
  refine ⟨a.infinite,a.infinite.exceptional_mem,power_coverage (A:=A) a.infinite
    (real_control d) (by norm_num : (0:ℝ) < 172/3) (frequently_atTop.mpr ?_)⟩
  intro j
  obtain ⟨q,b,t,B,p,u,w⟩ := frequently_atTop.mp h (j+1)
  have r : Row d q := ⟨a,Or.inr t⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  refine ⟨n,by omega,r.multiplier.2.le,B,p,?_,?_⟩
  · intro i l
    rw [crit_Q,Complex.norm_real,Real.norm_eq_abs]
    exact u (i+1) (by omega) (by omega)
  rw [crit_Q,Complex.norm_real,Real.norm_eq_abs,show 6+2*(28/13:ℝ)=134/13 by norm_num]
  push_cast at w
  exact w

end Rings

end
end MandelbrotArea.Periods.Pushforward
