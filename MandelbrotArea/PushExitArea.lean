module

public import MandelbrotArea.PushCorePole
public import MandelbrotArea.PushExit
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
# An upper bound on the escaped area in a disk about the critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

@[expose] public def exitArea (c : ℂ) (m : ℕ) (r : ℝ) :=
  volume.real (ball c r ∩ gone c m)

public lemma exit_area_integral (l : 0 < n) (u : clearance c n B) (p : 0 < B)
    (w : 0 < r) (e : 4*r*weights c n ≤ B^2) (m : ℕ) :
    exitArea c m r ≤ 2*r * ∫ z in gone c m, ‖poles n (fun i ↦ critical i c) (invDyn c) z‖ := by
  let f := poles n (fun i ↦ critical i c) (invDyn c)
  have j : IntegrableOn (fun z ↦ ‖f z‖) (gone c m) :=
    ((poles_integrable n _ _ 4).mono_set sdiff_subset).norm
  have b : IntegrableOn (fun _ ↦ (1:ℝ)) (ball c r ∩ gone c m) :=
    (integrableOn_const (μ:=volume) (C:=(1:ℝ)) (s:=ball c r)
      measure_ball_lt_top.ne).mono_set inter_subset_left
  have t : (∫ _z in ball c r ∩ gone c m, (1:ℝ)) ≤ ∫ z in ball c r ∩ gone c m, 2*r*‖f z‖ := by
    apply setIntegral_mono_ae_restrict b ((j.mono_set inter_subset_right).const_mul _)
    filter_upwards [ae_restrict_mem (measurableSet_ball.inter (gone_measurable c m)),
      ae_restrict_of_ae (ae_different c)] with z y a
    exact pole_dominates l u p w e y.1 a
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at t
  exact t.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set j
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ h ↦ h.2))
      (by positivity))

public theorem exit_area (s : InfiniteReturns c) (l : 0 < n) (u : clearance c n B)
    (p : 0 < B) (w : 0 < r) (e : 4*r*weights c n ≤ B^2) (m : ℕ) :
    exitArea c m r ≤ 16*π*r*m*(‖signed n (invDyn c)‖+‖invDyn c n‖) := by
  have t := (chain s.nonzero n).exit_mass
    (show ‖c‖ ≤ 2 from critical_bound s.exceptional_mem.1 0) rfl m
  exact (exit_area_integral l u p w e m).trans
    ((mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2*r)).trans (le_of_eq (by ring)))

end
end MandelbrotArea.Periods.Pushforward
