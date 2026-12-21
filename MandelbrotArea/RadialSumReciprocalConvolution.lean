module

public import MandelbrotArea.RadialSumReciprocalMajorant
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

/-!
# The endpoints of the Taylor convolution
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

public theorem cayley_start (U : ↑components) (v : Turn) :
    ‖coeff (transition v (parentBranch U v)) 0‖ ≤ 2 ∧
    ‖coeff (normalized (U,v)) 0‖ ≤ 2 := by
  have a := transition_bound (branch_contact U v) (mem_ball_self one_pos)
  rw [norm_zero,sub_zero,one_mul,sub_zero,norm_one,mul_one] at a
  simpa [coeff] using And.intro a ((smaller U v (mem_ball_self one_pos)).trans a)

public lemma convolution (a : ‖coeff f 0‖ ≤ 2) (b : ‖coeff g 0‖ ≤ 2)
    (u : ∀ k : ℕ, 0 < k → ‖coeff f k‖ ≤ 4) (v : ∀ k : ℕ, 0 < k → ‖coeff g k‖ ≤ 4)
    (l : 0 < j) :
    ‖∑ k ∈ Finset.range (j+1), coeff f k * coeff g (j-k)‖ ≤ 16*(j:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [Finset.sum_range_succ,Finset.sum_range_succ',tsub_self,tsub_zero]
  have x := (norm_mul _ _).le.trans (mul_le_mul a (v _ l) (norm_nonneg _) (by norm_num))
  have y := (norm_mul _ _).le.trans (mul_le_mul (u _ l) b (norm_nonneg _) (by norm_num))
  have z := Finset.sum_le_card_nsmul (Finset.range n) (fun k ↦
    ‖coeff f (k+1) * coeff g (n+1-(k+1))‖) 16 (by
      intro k e
      have h := Finset.mem_range.mp e
      rw [norm_mul]
      exact (mul_le_mul (u _ (by omega)) (v _ (by omega)) (norm_nonneg _) (by norm_num)).trans
        (by norm_num))
  rw [Finset.card_range,nsmul_eq_mul] at z
  push_cast at z y ⊢
  linarith only [x,y,z]

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
