module

public import MandelbrotArea.RadialSumCandidateGridSorted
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
# Tracking the actual local expansion in a rounded critical orbit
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

/-- The grid need only resolve the accumulated distortion of the
particular orbit. `size` and `speed` bound its derivatives with integer
arithmetic. -/
@[expose] public def size (p : G) : ℕ := p.x.natAbs + p.y.natAbs
@[expose] public def speed (h : ℕ) (p : G) : ℕ :=
  1024*(size p + max p.x.natAbs p.y.natAbs)/L h + 2
@[expose] public def bound (h : ℕ) (s : State) : ℕ :=
  (size s.d + size s.j)/L h + 1

/-- The three error coefficients multiply `radius`, `radius` and
`radius^2` for the orbit, derivatives and affine approximation. -/
public structure Frame where
  s : State
  u : ℕ
  v : ℕ
  t : ℕ

@[expose] public def frame (h : ℕ) (c : G) : Frame :=
  ⟨⟨c,unit h,unit h⟩,1,0,0⟩

@[expose] public def Frame.advance (f : Frame) (h : ℕ) (c : G) : Frame :=
  let A := speed h f.s.a
  ⟨f.s.step h c, A*f.u/1024+3, A*f.v/1024 + 2*f.u*bound h f.s+2,
    A*f.t/1024+f.u*f.u+3⟩

@[expose] public def Frame.ready (f : Frame) (h r : ℕ) : Bool :=
  decide (f.v*(2*bound h f.s+1)*H ≤ J h) && decide (200*(f.t+1) < J h) &&
    f.s.good h r

@[expose] public def visit (h : ℕ) (c : G) (r : ℕ) (f : Frame) : ℕ → Bool
  | 0 => f.ready h r
  | n+1 => decide (2097152*f.u ≤ J h) && decide (L h ^ 2 ≤ H*f.s.a.sq) &&
      visit h c r (f.advance h c) n

@[expose] public def pass (h : ℕ) (u : Seed) (x : ℤ) : Bool :=
  decide (x + margin h < u.c.x) && decide ((margin h:ℤ) < u.c.y) &&
  decide (4 ≤ u.n) && decide (u.n % 2 = 0) &&
  visit h u.c u.t (frame h u.c) u.n

@[expose] public def audit (h : ℕ) (x : ℤ) : List Seed → Bool
  | [] => true
  | u::us => pass h u x && audit h (u.c.x+margin h) us

public lemma upper (x y : ℕ) (hy : 0 < y) :
    (x:ℝ)/y ≤ ((x/y:ℕ):ℝ)+1 := by
  rw [div_le_iff₀ (by exact_mod_cast hy : 0 < (y:ℝ))]
  have a := Nat.div_add_mod x y
  have b := Nat.mod_lt x hy
  have e : x ≤ (x/y+1)*y := by rw [add_mul,one_mul,mul_comm]; omega
  exact_mod_cast e

private lemma rect (p : G) (h : ℕ) :
    ‖p.val h‖ ≤ (size p:ℝ)/L h := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [G.norm_sq,div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have e : p.sq ≤ size p ^ 2 := by
    unfold G.sq size
    nlinarith [Nat.zero_le (p.x.natAbs*p.y.natAbs)]
  exact_mod_cast e

private lemma bridge (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) :
    4*(x^2+y^2) ≤ (x+y+max x y)^2 := by
  rcases le_total x y with d|d
  · rw [max_eq_right d]
    nlinarith [mul_le_mul_of_nonneg_left d a]
  · rw [max_eq_left d]
    nlinarith [mul_le_mul_of_nonneg_left d b]

public lemma speed_le (p : G) (h : ℕ) :
    2*‖p.val h‖ + 1/1024 ≤ (speed h p:ℝ)/1024 := by
  have b : 2*‖p.val h‖ ≤ ((size p:ℝ)+max (p.x.natAbs:ℝ) p.y.natAbs)/L h := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,G.norm_sq,div_pow,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simp only [G.sq,size,Nat.cast_add,Nat.cast_pow]
    convert bridge (p.x.natAbs:ℝ) p.y.natAbs (by positivity) (by positivity) using 1
    norm_num
  have e := upper (1024*(size p+max p.x.natAbs p.y.natAbs)) (L h)
    (by exact_mod_cast pos h)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_max,mul_div_assoc] at e
  rw [speed,Nat.cast_add,Nat.cast_ofNat]
  linarith

public lemma derivative_le (s : State) (h : ℕ) :
    ‖s.d.val h‖ ≤ bound h s ∧ ‖s.j.val h‖ ≤ bound h s := by
  have e := upper (size s.d+size s.j) (L h) (by exact_mod_cast pos h)
  rw [Nat.cast_add,add_div] at e
  rw [bound,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith [rect s.d h,rect s.j h,norm_nonneg (s.d.val h),norm_nonneg (s.j.val h)]

end Adaptive

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
