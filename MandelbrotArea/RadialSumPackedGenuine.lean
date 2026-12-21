module

public import MandelbrotArea.RadialSumPackedInterchange
public import MandelbrotArea.RadialSumAnnulusAlgebraic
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
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# Every actual chart as an absolutely convergent sum of finite expressions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

public lemma modes_at (U : ↑components) (m : z ∈ ball (0:ℂ) 1) :
    HasSum (fun i ↦ modes U i*z^i) (deriv (extended U) z) := by
  have e := Collar.spec U
  exact RadialSum.expand (fun w hw ↦ (e.analytic w hw).deriv)
    ((mem_ball_zero_iff.mp m).trans (lt_add_of_pos_right _ e.pos))

public lemma modes_alg (U : ↑components) (i : ℕ) : IsAlgebraic ℚ (modes U i) := by
  have e : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one)
      (fun _ hz ↦ (Arc.restrict U hz).symm)
  have b : Periods.coefficient (central U) (i+1) = coeff (extended U) (i+1) := by
    rw [Periods.coefficient,e.iteratedDeriv_eq,coeff]
  rw [modes_link,b]
  apply mem_algebraicClosure_iff.mp
  exact Lauricella.K.mul_mem (Lauricella.K.add_mem (Lauricella.K.natCast_mem _) Lauricella.K.one_mem)
    (Moments.coefficients_alg _ _)

@[expose] public def term (s : ℝ) (U : ↑components) (x : ℕ × ℕ) :=
  (modes U x.1*conj (modes U x.2))*entry s x.1 x.2

public theorem term_named (a : Scale s) (b : Named (s:ℂ)) (U : ↑components) (x : ℕ × ℕ) :
    Named (term s U x) :=
  named_mul (named_mul (named_algebraic (modes_alg _ _)) (named_conjugate (modes_alg _ _)))
    (finite_moment a b _ _)

public lemma continuous_density (U : ↑components) :
    ContinuousOn (density (extended U)) (closedBall 0 1) := by
  have H : ContinuousOn (deriv (extended U)) (closedBall 0 1) :=
    fun _ m ↦ (at_circle U (mem_closedBall_zero_iff.mp m)).deriv.continuousAt.continuousWithinAt
  exact Complex.continuous_ofReal.comp_continuousOn (H.norm.pow 2)

set_option maxHeartbeats 750000 in
public theorem push (a : Scale s) (U : ↑components) (g : ℂ → ℂ)
    (c : Continuous g) (u : MapsTo g (ball (0:ℂ) 1) (ball 0 1)) :
    HasSum (fun x : ℕ × ℕ ↦ (modes U x.1*conj (modes U x.2)) *
      evaluate s (basis x.1 x.2 ∘ g)) (evaluate s (density (extended U) ∘ g)) := by
  have b : MapsTo g (closedBall (0:ℂ) 1) (closedBall 0 1) := by
    rw [← closure_ball _ one_ne_zero]
    exact u.closure c
  let Y := fun x : ℕ × ℕ ↦ fun z : ℂ ↦ (modes U x.1*conj (modes U x.2))*basis x.1 x.2 (g z)
  have A (x : ℕ × ℕ) : ContinuousOn (Y x) (closedBall 0 1) :=
    (continuous_const.mul ((continuous_basis _ _).comp c)).continuousOn
  have P (z : ℂ) (m : z ∈ ball (0:ℂ) 1) :
      HasSum (fun x ↦ Y x z) ((density (extended U) ∘ g) z) := by
    have t := modes_at U (u m)
    have r := Complex.hasSum_conj'.mpr t
    rw [comp_apply,density,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    refine (t.mul r (summable_mul_of_summable_norm t.summable.norm r.summable.norm)).congr_fun ?_
    intro x
    simp only [Y,basis,map_mul,map_pow]
    ring
  have D : Summable (fun x : ℕ × ℕ ↦ ‖modes U x.1‖*‖modes U x.2‖) :=
    summable_mul_of_summable_norm (modes_summable U).norm.norm (modes_summable U).norm.norm
  refine (interchange a ((continuous_density U).comp c.continuousOn b) A P D ?_).congr_fun
    (fun x ↦ (mul s (modes U x.1*conj (modes U x.2)) (basis x.1 x.2 ∘ g)).symm)
  intro x z m
  have t := (mem_ball_zero_iff.mp (u m)).le
  simp only [Y,basis,norm_mul,norm_pow,Complex.norm_conj]
  apply mul_le_of_le_one_right (by positivity)
  exact (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) t)).trans (pow_le_one₀ (norm_nonneg _) t)

public theorem actual (a : Scale s) (U : ↑components) :
    HasSum (term s U) (potential s (extended U):ℂ) := by
  rw [← value a]
  exact push a U id continuous_id (fun _ m ↦ m)

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
