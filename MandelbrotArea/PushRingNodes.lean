module

public import MandelbrotArea.PushRingFrame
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
# A set of interpolation nodes with controlled transform values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public lemma summand (p : 0 < r) (a : (1:ℝ) ≤ i)
    (b : dist z c ≤ (i:ℝ)^2*(i+1)*r)
    (j : ((i:ℝ)^2*r/2)^2 * ‖w‖ ≤ 2^22*(m:ℝ)*δ) :
    r * ‖(z-c)*w‖ ≤ 2^25*(m:ℝ)*δ := by
  have l : (i:ℝ)^2 * (i+1) ≤ 2*(i:ℝ)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (by nlinarith : (i:ℝ)+1 ≤ 2*(i:ℝ)^2) (sq_nonneg (i:ℝ))]
  have e := b.trans (mul_le_mul_of_nonneg_right l p.le)
  rw [norm_mul,← dist_eq_norm]
  linarith only [j,mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ r*‖w‖)]

public lemma node_local (s : InfiniteReturns c) (l : 0 < m) (p : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * r) (u : 2*(k:ℝ)^3*r ≤ 1)
    (n : ℕ)
    (y : 0 < A) (h : (∫ z in ball c (2*(k:ℝ)^3*r) ∩ gone c m, ‖transform c n z‖) ≤ 8*π*A)
    (a : i ∈ indices k) :
    ∃ z, (i:ℝ)^3*r ≤ dist z c ∧ dist z c ≤ (i:ℝ)^2*(i+1)*r ∧
      r * ‖(z-c)*transform c n z‖ ≤ 2^25*(m:ℝ)*A := by
  have yi : 0 < (i:ℝ) := zero_lt_one.trans_le (ip a)
  let R := (i:ℝ)^3*r + (i:ℝ)^2*r/2
  have t : r ≤ R := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=3) (ip a)) p.le,
      show 0 ≤ (i:ℝ)^2*r by positivity]
  have b : R ≤ 1 := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right (cube_le a) p.le,u,
      show 0 ≤ (i:ℝ)^2*r by positivity]
  obtain ⟨z,e,v,g⟩ := sample_local (t₀:=2*(k:ℝ)^3*r) s l (by positivity : 0 < (i:ℝ)^2*r/2)
    (d.trans (mul_le_mul_of_nonneg_left t (norm_nonneg _)))
    (le_add_of_nonneg_left (by positivity)) b n y (by
      unfold R
      linarith only [mul_le_mul_of_nonneg_right (cube_le a) p.le]) h
  unfold R at e v
  have w : dist z c ≤ (i:ℝ)^2*(i+1)*r := by linarith only [v]
  exact ⟨z,by linarith only [e],w,summand p (ip a) w g⟩

public theorem nodes_local (s : InfiniteReturns c) (l : 0 < m) (p : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * r) (u : 2*(k:ℝ)^3*r ≤ 1) (n : ℕ)
    (y : 0 < A) (h : (∫ z in ball c (2*(k:ℝ)^3*r) ∩ gone c m, ‖transform c n z‖) ≤ 8*π*A) :
    ∃ v, Frame c k r v ∧ ∀ i ∈ indices k,
      r * ‖(v i-c)*transform c n (v i)‖ ≤ 2^25*(m:ℝ)*A := by
  choose! v a b e using fun i hi ↦ node_local s l p d u n y h (i:=i) hi
  exact ⟨v,⟨p,a,b⟩,e⟩

public lemma node (s : InfiniteReturns c) (l : 0 < m) (p : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * r) (u : 2*(k:ℝ)^3*r ≤ 1)
    (n : ℕ) (a : i ∈ indices k) :
    ∃ z, (i:ℝ)^3*r ≤ dist z c ∧ dist z c ≤ (i:ℝ)^2*(i+1)*r ∧
      r * ‖(z-c)*transform c n z‖ ≤ 2^25*(m:ℝ)^2*error c n := by
  rw [show 2^25*(m:ℝ)^2*error c n = 2^25*m*(m*error c n) by ring]
  exact node_local s l p d u n (mul_pos (by positivity) (error_pos s n)) (sample_integral s m n _) a

public theorem nodes (s : InfiniteReturns c) (l : 0 < m) (p : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * r) (u : 2*(k:ℝ)^3*r ≤ 1) (n : ℕ) :
    ∃ v, Frame c k r v ∧ ∀ i ∈ indices k,
      r * ‖(v i-c)*transform c n (v i)‖ ≤ 2^25*(m:ℝ)^2*error c n := by
  choose! v a b e using fun i h ↦ node s l p d u n (i:=i) h
  exact ⟨v,⟨p,a,b⟩,e⟩

end Rings

end
end MandelbrotArea.Periods.Pushforward
