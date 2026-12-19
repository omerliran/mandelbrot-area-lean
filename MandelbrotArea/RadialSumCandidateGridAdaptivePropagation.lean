module

public import MandelbrotArea.RadialSumCandidateGridAdaptiveCore
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A first-derivative inclusion test adapted to the critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Adaptive

variable {h : ℕ} {f₀ : Frame} {C : G}

private lemma guard (g : 2097152*f₀.u ≤ J h) :
    (f₀.u:ℝ)*radius h ≤ 1/2097152 := by
  rw [radius,mul_one_div,div_le_div_iff₀ (Grid.size h) (by norm_num)]
  have a : 2097152*(f₀.u:ℝ) ≤ (J h:ℝ) := by exact_mod_cast g
  linarith

private lemma gain (g : 2097152*f₀.u ≤ J h) (x : ℕ) :
    2*(‖f₀.s.a.val h‖+f₀.u*radius h)*x ≤ ((speed h f₀.s.a*x/1024:ℕ):ℝ)+1 := by
  have d : 2*(‖f₀.s.a.val h‖+f₀.u*radius h) ≤ (speed h f₀.s.a:ℝ)/1024 := by
    linarith [guard g,speed_le f₀.s.a h]
  have e := upper (speed h f₀.s.a*x) 1024 (by decide)
  rw [Nat.cast_mul,Nat.cast_ofNat] at e
  linarith [mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ (x:ℝ))]

@[expose] public def Accurate (h n : ℕ) (C : G) (f₀ : Frame) :=
  Orbit.Enclosure (C.val h) (radius h) n (f₀.s.a.val h) (f₀.s.d.val h)
    (f₀.u*radius h) (f₀.v*radius h) (f₀.t*radius h^2)
    (‖f₀.s.j.val h‖ + f₀.v*radius h)

public lemma initial (h : ℕ) (C : G) : Accurate h 0 C (frame h C) := by
  simp only [Accurate,frame,unit_val,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,
    norm_one,add_zero]
  exact Orbit.initial _ _

public theorem advance (s : Accurate h n C f₀) (g : 2097152*f₀.u ≤ J h)
    (v : L h ^ 2 ≤ H*f₀.s.a.sq) : Accurate h (n+1) C (f₀.advance h C) := by
  have r := small h
  have r₂ := radius_sq h
  have d := derivative_le f₀.s h
  have j := norm_error (f₀.s.a.double_error f₀.s.j h)
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at j
  have e : ‖f₀.s.a.val h^2+C.val h-(f₀.s.step h C).a.val h‖ ≤ radius h^2 := by
    simp only [State.step,G.sum,add_sub_add_right_eq_sub,pow_two (f₀.s.a.val h)]
    linarith [f₀.s.a.round f₀.s.a h,sq_nonneg (radius h)]
  have t : ‖2*f₀.s.a.val h*f₀.s.d.val h + 1 - (f₀.s.step h C).d.val h‖ ≤ radius h^2 := by
    simp only [State.step,G.sum,unit_val,add_sub_add_right_eq_sub]
    exact f₀.s.a.double_error f₀.s.d h
  have k := mul_le_mul_of_nonneg_right (gain g f₀.v) r.le
  have p := mul_le_mul_of_nonneg_left d.2 (by positivity : 0 ≤ (f₀.u:ℝ)*radius h)
  unfold Accurate
  refine Orbit.step s (by linarith [guard g,G.away v]) le_rfl d.1 e t ?_ ?_ ?_ ?_
  · simp only [Frame.advance,Nat.cast_add,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right (gain g f₀.u) r.le,
      sq_nonneg ((f₀.u:ℝ)*radius h)]
  · simp only [Frame.advance,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  · simp only [Frame.advance,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have m := mul_le_mul_of_nonneg_right (gain g f₀.t) (sq_nonneg (radius h))
    have z := mul_le_mul_of_nonneg_left (little h) (sq_nonneg (radius h))
    linarith [show 0 ≤ (f₀.u:ℝ)*radius h*f₀.t*radius h^2 by positivity]
  · simp only [Frame.advance,State.step,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith

public theorem trajectory {t m : ℕ} (s : Accurate h n C f₀)
    (u : visit h C t f₀ m = true) :
    ∃ v, Accurate h (n+m) C v ∧ v.ready h t = true := by
  induction m generalizing f₀ n with
  | zero => exact ⟨f₀,s,u⟩
  | succ m ih =>
    simp only [visit,Bool.and_eq_true,decide_eq_true_eq] at u
    have t := advance s u.1.1 u.1.2
    rw [show n+m.succ = n+1+m by omega]
    exact ih t u.2

public lemma squared (e : f₀.v*(2*bound h f₀.s+1)*H ≤ J h)
    (a : ‖z‖ ≤ bound h f₀.s)
    (r : ‖w‖ ≤ ‖z‖+f₀.v*radius h) :
    ‖w‖^2 ≤ ‖z‖^2 + 1/(H:ℝ) := by
  have m : 0 < (H:ℝ) := by unfold H; positivity
  have p : (f₀.v:ℝ)*radius h*(2*bound h f₀.s+1) ≤ 1/H := by
    have u : (f₀.v:ℝ)*(2*bound h f₀.s+1)*H ≤ J h := by exact_mod_cast e
    have q := Grid.size h
    rw [radius]
    field_simp
    linarith
  have k : 0 ≤ (f₀.v:ℝ)*radius h := by have := small h; positivity
  have t : (f₀.v:ℝ)*radius h ≤ 1 := by
    have r : 1/(H:ℝ) ≤ 1 := by norm_num [H]
    linarith [mul_nonneg k (by positivity : 0 ≤ (bound h f₀.s:ℝ))]
  linarith [pow_le_pow_left₀ (norm_nonneg _) r 2,mul_le_mul_of_nonneg_left a k,
    mul_le_mul_of_nonneg_left t k]

end Adaptive

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
