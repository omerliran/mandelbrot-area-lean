module

public import MandelbrotArea.RadialSumPackingFoldTwo
public import MandelbrotArea.RadialSumAnnulusBergman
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
# A weighted disk average common to all parents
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

public lemma continuous_insert (s : ℝ) (v : Turn) : Continuous (insert s v) :=
  continuous_iff_continuousAt.mpr (fun z ↦ (entire s v z).continuousAt)

public lemma closed (a : Scale s) (v : Turn) :
    MapsTo (insert s v) (closedBall (0:ℂ) 1) (closedBall 0 1) := by
  rw [← closure_ball _ one_ne_zero]
  exact (maps a v).closure (continuous_insert _ _)

public lemma compose (a : Scale s) (v : Turn) (h : ContinuousOn f (closedBall 0 1)) :
    ContinuousOn (f ∘ insert s v) (closedBall 0 1) :=
  h.comp (continuous_insert _ _).continuousOn (closed a v)

public lemma nn (p : ℕ) (v : Turn) : 0 ≤ discount p v := by unfold discount; positivity

public lemma mass_nn (h : 3 ≤ p) : 0 ≤ mass p :=
  (discount_sum h).nonneg (nn p)

public lemma majorize {u : ι → ℂ} {w : ι → ℝ}
    (z : HasSum w A) (b : ∀ i, ‖u i‖ ≤ w i) :
    Summable u ∧ ‖∑' i, u i‖ ≤ A := by
  have G := Summable.of_norm_bounded z.summable b
  exact ⟨G,(norm_tsum_le_tsum_norm G.norm).trans
    ((G.norm.tsum_le_tsum b z.summable).trans_eq z.tsum_eq)⟩

/-- Test a function on the whole disk and then on every image of
that disk, with weights given by the squared derivative factors. -/
@[expose] public def layer (s : ℝ) : ℕ → (ℂ → ℂ) → ℂ
  | 0,f => ∫ z in ball (0:ℂ) 1, f z
  | n+1,f => ∑' v, (discount 4 v:ℂ) * layer s n (f ∘ insert s v)

public lemma estimate (a : Scale s)
    (b : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ C) (n : ℕ) :
    ‖layer s n f‖ ≤ mass 4 ^ n * (C*π) := by
  induction n generalizing f with
  | zero =>
    have G := norm_setIntegral_le_of_norm_le_const
      (μ:=volume) measure_ball_lt_top b
    rwa [layer,pow_zero,one_mul,← show volume.real (ball (0:ℂ) 1) = π by
      rw [Univalent.Cut.ball_area _ zero_le_one,one_pow,one_mul]]
  | succ n ih =>
    rw [layer,pow_succ',mul_assoc]
    apply (majorize ((discount_sum (by decide : 3 ≤ 4)).mul_right
      (mass 4^n*(C*π))) ?_).2
    intro v
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (nn _ _)]
    apply mul_le_mul_of_nonneg_left _ (nn _ _)
    exact ih (fun _ l ↦ b _ (maps a v l))

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
