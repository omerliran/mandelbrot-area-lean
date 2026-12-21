module

public import MandelbrotArea.RadialSumPackedIntegral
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
# Linearity for continuous functions on the closed disk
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

public lemma local_integrable (h : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball 0 1) volume :=
  (h.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

public lemma row (a : Scale s) (h : ContinuousOn f (closedBall 0 1)) (n : ℕ) :
    Summable (fun v ↦ (discount 4 v:ℂ)*layer s n (f ∘ insert s v)) :=
  (across a h).prod_symm.prod_factor n

public lemma layer_add (a : Scale s) (h : ContinuousOn f (closedBall 0 1))
    (l : ContinuousOn g (closedBall 0 1)) (n : ℕ) :
    layer s n (fun z ↦ f z + g z) = layer s n f + layer s n g := by
  induction n generalizing f g with
  | zero => exact integral_add (local_integrable h) (local_integrable l)
  | succ n ih =>
    rw [layer,layer,layer,← (row a h n).tsum_add (row a l n)]
    apply tsum_congr
    intro v
    rw [← mul_add,← ih (compose a v h) (compose a v l)]
    rfl

public lemma layer_mul (s : ℝ) (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    layer s n (fun z ↦ c*f z) = c*layer s n f := by
  induction n generalizing f with
  | zero => exact integral_const_mul _ _
  | succ n ih =>
    rw [layer,layer,← tsum_mul_left]
    apply tsum_congr
    intro v
    rw [mul_left_comm c,← ih]
    rfl

public lemma layer_congr (a : Scale s) (h : EqOn f g (ball 0 1)) (n : ℕ) :
    layer s n f = layer s n g := by
  induction n generalizing f g with
  | zero => exact setIntegral_congr_fun measurableSet_ball h
  | succ n ih =>
    rw [layer,layer]
    exact tsum_congr fun v ↦ congrArg ((discount 4 v:ℂ)*·)
      (ih (show EqOn (f ∘ insert s v) (g ∘ insert s v) (ball 0 1) from
        fun _ m ↦ h (maps a v m)))

public lemma add (a : Scale s) (h : ContinuousOn f (closedBall 0 1))
    (l : ContinuousOn g (closedBall 0 1)) :
    evaluate s (fun z ↦ f z + g z) = evaluate s f + evaluate s g := by
  simp only [evaluate,layer_add a h l]
  exact (converges a h).tsum_add (converges a l)

public lemma mul (s : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    evaluate s (fun z ↦ c*f z) = c*evaluate s f := by
  simp only [evaluate,layer_mul,tsum_mul_left]

public lemma sum (a : Scale s) (I : Finset ι) (Y : ι → ℂ → ℂ)
    (h : ∀ i ∈ I, ContinuousOn (Y i) (closedBall 0 1)) :
    evaluate s (fun z ↦ ∑ i ∈ I, Y i z) = ∑ i ∈ I, evaluate s (Y i) := by
  induction I using Finset.induction_on with
  | empty =>
    have r := mul s 0 (fun _ ↦ 0)
    simpa using r
  | @insert i I q ih =>
    simp_rw [Finset.sum_insert q]
    have p (j) (l : j ∈ I) := h j (Finset.mem_insert_of_mem l)
    rw [add a (h i (Finset.mem_insert_self ..)) (continuousOn_finsetSum _ p),ih p]

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
