module

public import MandelbrotArea.QuadFlightSheet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Disjointness through an injective return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
public structure Tower (c : ℂ) (p : ℕ) (U : Set ℂ) : Prop where
  measurable : MeasurableSet U
  injective : InjOn ((quad c)^[p]) U
  bounded : ∀ i ≤ p, level c U i ⊆ ball 0 4
  misses : ∀ i, 0 < i → i < p → Disjoint (level c U i) (level c U p)

namespace Tower
variable (τ : Tower c p U)
include τ

public lemma inj (l : i ≤ p) : InjOn ((quad c)^[i]) U := by
  intro x hx y hy e
  apply τ.injective hx hy
  rw [← Nat.sub_add_cancel l,iterate_add_apply,e,iterate_add_apply]

public lemma measurable_level (l : i ≤ p) : MeasurableSet (level c U i) :=
  τ.measurable.image_of_continuousOn_injOn
    (fun z _ ↦ (state c z i).2.continuousAt.continuousWithinAt) (τ.inj l)

public lemma one (l : i < p) : InjOn (quad c) (level c U i) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
  have b := τ.inj (i:=i+1) l hx hy (by rw [iterate_succ_apply',iterate_succ_apply']; exact e)
  rw [b]

public lemma disjoint (l : i < j) (b : j ≤ p) (v : j < p+i) :
    Disjoint (level c U i) (level c U j) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  apply disjoint_left.mp (τ.misses (p-j+i) (by omega) (by omega))
    (show (quad c)^[p-j+i] x ∈ level c U (p-j+i) from ⟨x,hx,rfl⟩)
  refine ⟨y,hy,?_⟩
  rw [iterate_add_apply,← e,← iterate_add_apply,Nat.sub_add_cancel b]

end Tower

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
