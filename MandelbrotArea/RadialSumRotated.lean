module

public import MandelbrotArea.RadialSumPotential
public import MandelbrotArea.LauricellaAreas
public import MandelbrotArea.LauricellaExpression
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
# Algebraic rotations of inverse multiplier charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open Lauricella
open Polynomial (X aeval_X)

public structure Angle (z : ℂ) : Prop where
  algebraic : z ∈ K
  unit : ‖z‖ = 1

public lemma Angle.one : Angle 1 := ⟨K.one_mem,norm_one⟩

public lemma Angle.mul (h : Angle a) (g : Angle b) : Angle (a*b) :=
  ⟨K.mul_mem h.algebraic g.algebraic,by rw [norm_mul,h.unit,g.unit,one_mul]⟩

public lemma Angle.of_turn (w : Turn) : Angle w.val :=
  ⟨alg_root (zero_lt_one.trans w.property) (pow_orderOf_eq_one w.val),unit_norm w⟩

@[expose] public def rotate (U : ↑components) (a z : ℂ) := extended U (a*z)

public lemma rotation_algebraic {x y : ℂ} (h : Angle a) (p : IsAlgebraic (Base (a*x)) y) :
    IsAlgebraic (Base x) y := by
  have b : IsAlgebraic (Base x) a :=
    (mem_algebraicClosure_iff.mp h.algebraic).extendScalars
      (algebraMap ℚ (Base x)).injective
  have c := b.mul (alg_base (x:=x) (u:=x) ⟨X,aeval_X _⟩)
  unfold Base at p c ⊢
  rw [← Algebra.adjoin_singleton_eq_range_aeval] at p c ⊢
  exact p.adjoin_of_forall_isAlgebraic fun z t ↦ (mem_singleton_iff.mp t.1).symm ▸ c

public lemma rotated_both (U : ↑components) (h : Angle a) (e : z ∈ Lauricella.unit) :
    IsAlgebraic (Base z) (rotate U a z) ∧
      IsAlgebraic (Base z) (reflect (rotate U a) z) := by
  have y : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp e
  have d : a*z ∈ Lauricella.unit := mem_sphere_zero_iff_norm.mpr
    (by rw [norm_mul,h.unit,y,mul_one])
  obtain ⟨s,t⟩ := both (Collar.spec U) d
  have g (w : ℂ) (u : ‖w‖ = 1) : conj w⁻¹ = w := by
    rw [map_inv₀]
    exact (eq_inv_of_mul_eq_one_left (by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u]; norm_num)).symm
  rw [Lauricella.reflect,g (a*z) (mem_sphere_zero_iff_norm.mp d)] at t
  rw [Lauricella.reflect,g z y]
  exact ⟨rotation_algebraic h s,rotation_algebraic h t⟩

public lemma rotated_analytic (U : ↑components) (h : Angle a)
    (e : r ≤ 1+Collar.width U) : AnalyticOnNhd ℂ (rotate U a) (closedBall 0 r) := by
  intro z hz
  have g : a*z ∈ closedBall (0:ℂ) (1+Collar.width U) := by
    rw [mem_closedBall_zero_iff,norm_mul,h.unit,one_mul]
    exact (mem_closedBall_zero_iff.mp hz).trans e
  exact ((Collar.spec U).analytic _ g).comp (analyticAt_const.mul analyticAt_id)

public lemma rotated_coeff (f : ℂ → ℂ) (u : AnalyticAt ℂ f 0) (a : ℂ) (n : ℕ) :
    taylor (fun z ↦ f (a*z)) n = a^n*taylor f n := by
  suffices g : iteratedDeriv n (fun z ↦ f (a*z)) 0 = a^n * iteratedDeriv n f 0 by
    rw [taylor,taylor,g,mul_div_assoc]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e : deriv (fun z ↦ f (a*z)) =ᶠ[𝓝 0] fun z ↦ a*deriv f (a*z) := by
      have x : Tendsto (fun z : ℂ ↦ a*z) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x:=a)).mul (tendsto_id (x:=𝓝 (0:ℂ)))
      filter_upwards [x.eventually u.eventually_analyticAt] with z v
      exact ((v.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul a)).deriv).trans
        (by rw [mul_one,mul_comm])
    rw [iteratedDeriv_succ',e.iteratedDeriv_eq,iteratedDeriv_const_mul_field,
      ih (deriv f) u.deriv,iteratedDeriv_succ',pow_succ',mul_assoc]

public lemma rotate_taylor (U : ↑components) (a : ℂ) (n : ℕ) :
    taylor (rotate U a) n = a^n * taylor (extended U) n :=
  rotated_coeff _ (at_circle U (by simp)) _ _

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
