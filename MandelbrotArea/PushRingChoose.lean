module

public import MandelbrotArea.PushRingArea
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
# Sampling the finite Cauchy transform at an adjustable radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

@[expose] public def error (c : ℂ) (n : ℕ) : ℝ :=
  ‖signed n (invDyn c)‖ + ‖invDyn c n‖

@[expose] public def transform (c : ℂ) (n : ℕ) : ℂ → ℂ :=
  poles n (fun i ↦ critical i c) (invDyn c)

public lemma error_pos (s : InfiniteReturns c) (n : ℕ) : 0 < error c n := by
  apply add_pos_of_nonneg_of_pos (norm_nonneg _)
  rw [invDyn,norm_inv]
  exact inv_pos.mpr (norm_pos_iff.mpr (s.nonzero n))

public lemma sample_mono (b : V ⊆ U)
    (a : (∫ z in U ∩ gone c m, ‖transform c n z‖) ≤ 8*π*A) :
    (∫ z in V ∩ gone c m, ‖transform c n z‖) ≤ 8*π*A :=
  le_trans (setIntegral_mono_set
    ((poles_integrable n _ _ 4).mono_set (inter_subset_right.trans sdiff_subset)).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ h ↦ ⟨b h.1,h.2⟩)) a

public lemma sample_integral (s : InfiniteReturns c) (m n : ℕ) (U : Set ℂ) :
    (∫ z in U ∩ gone c m, ‖transform c n z‖) ≤ 8*π*(m*error c n) := by
  have j : IntegrableOn (fun z ↦ ‖transform c n z‖) (gone c m) :=
    ((poles_integrable n _ _ 4).mono_set sdiff_subset).norm
  have a := (chain s.nonzero n).exit_mass
    (show ‖c‖ ≤ 2 from critical_bound s.exceptional_mem.1 0) rfl m
  apply (setIntegral_mono_set j (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ h ↦ h.2)).trans
  rw [show 8*π*(m*error c n) = m*(8*π*error c n) by ring]
  exact a

public lemma choose_local (l : 0 < m)
    (p : 0 < r) (e : π*r^2 ≤ 512^2*m*volume.real (ball x r ∩ gone c m)) (n : ℕ)
    (y : 0 < A) (a : (∫ z in ball x r ∩ gone c m, ‖transform c n z‖) ≤ 8*π*A) :
    ∃ z ∈ ball x r, r^2 * ‖transform c n z‖ ≤ 2^22*(m:ℝ)*A := by
  by_contra! h
  let δ := 2^22*(m:ℝ)*A
  have j : IntegrableOn (fun z ↦ ‖transform c n z‖) (gone c m) :=
    ((poles_integrable n _ _ 4).mono_set sdiff_subset).norm
  have b : IntegrableOn (fun _ ↦ δ) (ball x r ∩ gone c m) :=
    (integrableOn_const (μ:=volume) (C:=δ) (s:=ball x r)
      measure_ball_lt_top.ne).mono_set inter_subset_left
  have t : (∫ _z in ball x r ∩ gone c m, δ) ≤
      ∫ z in ball x r ∩ gone c m, r^2*‖transform c n z‖ := by
    apply setIntegral_mono_ae_restrict b ((j.mono_set inter_subset_right).const_mul _)
    filter_upwards [ae_restrict_mem (measurableSet_ball.inter (gone_measurable c m))]
      with z y using (h z y.1).le
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at t
  have w : volume.real (ball x r ∩ gone c m) * δ ≤ r^2 * (8*π*A) :=
    t.trans (mul_le_mul_of_nonneg_left a (sq_nonneg _))
  have g := mul_le_mul_of_nonneg_right e (show 0 ≤ δ by unfold δ;positivity)
  unfold δ at w g
  linarith only [g,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) m),
    show 0 < π*r^2*(m:ℝ)*A by positivity]

public lemma choose (s : InfiniteReturns c) (l : 0 < m)
    (p : 0 < r) (e : π*r^2 ≤ 512^2*m*volume.real (ball x r ∩ gone c m)) (n : ℕ) :
    ∃ z ∈ ball x r, r^2 * ‖transform c n z‖ ≤ 2^22*(m:ℝ)^2*error c n := by
  rw [show 2^22*(m:ℝ)^2*error c n = 2^22*m*(m*error c n) by ring]
  exact choose_local l p e n (mul_pos (by positivity) (error_pos s n)) (sample_integral s m n _)

public theorem sample_local {t₀ : ℝ} (s : InfiniteReturns c) (l : 0 < m) (p : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * R) (v : r ≤ R) (t : R ≤ 1) (n : ℕ)
    (y : 0 < A) (w : R + r ≤ t₀)
    (j : (∫ z in ball c t₀ ∩ gone c m, ‖transform c n z‖) ≤ 8*π*A) :
    ∃ z, R-r ≤ dist z c ∧ dist z c ≤ R+r ∧
      r^2*‖transform c n z‖ ≤ 2^22*(m:ℝ)*A := by
  obtain ⟨x,e,a⟩ := annular_area (c:=c) (critical_bound s.exceptional_mem.1 0) p d v t
  have h : ball x r ⊆ ball c t₀ := by
    intro z q
    exact mem_ball.mpr (by linarith [dist_triangle z x c,mem_ball.mp q])
  obtain ⟨z,b,y⟩ := choose_local l p a n y (sample_mono h j)
  exact ⟨z,by linarith [dist_triangle x z c,dist_comm z x,mem_ball.mp b],
    by linarith [dist_triangle z x c,mem_ball.mp b],y⟩

public theorem sample (s : InfiniteReturns c) (l : 0 < m) (p : 0 < r)
    (d : 6 ≤ ‖dyn c m‖ * R) (v : r ≤ R) (t : R ≤ 1) (n : ℕ) :
    ∃ z, R-r ≤ dist z c ∧ dist z c ≤ R+r ∧
      r^2*‖transform c n z‖ ≤ 2^22*(m:ℝ)^2*error c n := by
  obtain ⟨x,e,a⟩ := annular_area (c:=c) (critical_bound s.exceptional_mem.1 0) p d v t
  obtain ⟨z,b,y⟩ := choose s l p a n
  exact ⟨z,by linarith [dist_triangle x z c,dist_comm z x,mem_ball.mp b],
    by linarith [dist_triangle z x c,mem_ball.mp b],y⟩

end Rings

end
end MandelbrotArea.Periods.Pushforward
