module

public import MandelbrotArea.RadialSumReciprocalProjected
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
# A convergent correction for the actual area of all children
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

public theorem actual_total (U : ↑components) :
    Summable (fun x : Turn × ℕ ↦ modeArea U x.1 x.2) ∧
      (∑' x : Turn × ℕ, modeArea U x.1 x.2) ≤ volume.real attracting := by
  let φ (x : Turn × ℕ) : ↑centers × ℕ := (central (target (U,x.1)),x.2)
  have a : Injective φ := by
    intro x y e
    have u : central (target (U,x.1)) = central (target (U,y.1)) := congrArg Prod.fst e
    have t := congrArg componentOf u
    rw [central_spec,central_spec] at t
    exact Prod.ext (congrArg (@Prod.snd (↑components) Turn) (Affine.distinct t)) (congrArg (@Prod.snd (↑centers) ℕ) e)
  have s := center_series.summable.comp_injective a
  have B : (∑' x, (Function.uncurry centerTerm ∘ φ) x) ≤
      ∑' x, Function.uncurry centerTerm x := by
    apply Summable.tsum_le_tsum_of_inj φ a _ (fun _ ↦ le_rfl) s center_series.summable
    intro x _
    simp only [Function.uncurry,centerTerm]
    positivity
  exact ⟨s,B.trans_eq center_series.tsum_eq⟩

public theorem actual_eq (U : ↑components) :
    (∑' x : Turn × ℕ, modeArea U x.1 x.2) =
      ∑' v : Turn, volume.real (target (U,v)).val := by
  rw [(actual_total U).1.tsum_prod]
  exact tsum_congr (fun v ↦ (mode_sum U v).tsum_eq)

@[expose] public def correction (U : ↑components) (v : Turn) (j : ℕ) :=
  modeArea U v j - projected U v j

public theorem split (U : ↑components) :
    Summable (fun x : Turn × ℕ ↦ correction U x.1 x.2) ∧
    (∑' v : Turn, volume.real (target (U,v)).val) =
      (∑' x : Turn × ℕ, projected U x.1 x.2) + ∑' x : Turn × ℕ, correction U x.1 x.2 := by
  obtain ⟨δ,M,g⟩ := bounded_collar U
  have a := (actual_total U).1
  have b := (projected_total g).1
  refine ⟨a.sub b,?_⟩
  rw [← actual_eq]
  simp only [correction,a.tsum_sub b,add_sub_cancel]

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
