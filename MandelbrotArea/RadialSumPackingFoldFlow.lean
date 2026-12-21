module

public import MandelbrotArea.RadialSumPackingFoldLevels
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
# Conservation identity and tail over every remaining generation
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

/-- Sum of all model descendants, excluding the present chart. -/
public theorem balance (a : Scale s) (e : 1 < s) (g : Good f) :
    HasSum (fun v ↦ potential s (child s v f)) (potential s f-cost f) := by
  let D := fun v n ↦ level s n (child s v f)
  have p (v : Turn) : Summable (D v) := (total a e (good_child a v g)).1
  have q : Summable (fun v ↦ ∑' n, D v n) :=
    Summable.of_nonneg_of_le (fun _ ↦ positive _ _)
      (fun v ↦ (total a e (good_child a v g)).2) ((contraction a g).1.mul_left _)
  have b : Summable (uncurry D) :=
    (summable_prod_of_nonneg (fun _ ↦ level_nn _ _ _)).mpr ⟨p,q⟩
  apply q.hasSum_iff.mpr
  rw [← b.tsum_comm]
  unfold potential
  rw [(total a e g).1.tsum_eq_zero_add]
  simp only [level,D,add_sub_cancel_left]

public theorem levels_after (a : Scale s) (e : 1 < s) (g : Good f) (m : ℕ) :
    potential s f - ∑ i ∈ Finset.range m, level s i f ≤
      factor s ^ m * cap s * cost f := by
  have H := (total a e g).1
  have F := ((hasSum_geometric_of_lt_one (factor_nn s) (factor_lt e)).mul_left
    (factor s ^ m)).mul_right (cost f)
  have G (n : ℕ) : level s (m+n) f ≤ factor s ^ m * factor s ^ n * cost f :=
    (growth a g _).trans_eq (by rw [pow_add])
  have V := Summable.of_nonneg_of_le (fun _ ↦ level_nn _ _ _) G F.summable
  rw [potential,← H.sum_add_tsum_nat_add m,add_sub_cancel_left]
  simp_rw [Nat.add_comm _ m]
  exact (V.tsum_le_tsum G F.summable).trans_eq F.tsum_eq

public lemma sum_parents (a : Scale s) (e : 1 < s) :
    Summable (fun U ↦ potential s (extended U)) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ positive _ _)
    _ (component_total.summable.mul_left (cap s))
  intro U
  rw [← cost_chart U]
  exact (total a e (good_chart U)).2

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
