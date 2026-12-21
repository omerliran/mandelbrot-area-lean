module

public import MandelbrotArea.RadialSumReciprocalFamily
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
# Reciprocal coefficients in every component at fixed parent period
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

public lemma Valence.relabel [DecidableEq ι] {κ : Type} {h : κ → ι} {J : Finset κ}
    (v : Valence (J.image h) Y d) (a : Injective h) :
    Valence J (Y ∘ h) d := by
  intro w F k
  let g : κ × ℂ → ι × ℂ := fun x ↦ (h x.1,x.2)
  have e : Injective g := fun _ _ l ↦ Prod.ext (a (congrArg Prod.fst l)) (congrArg (@Prod.snd ι ℂ) l)
  rw [← Finset.card_image_of_injective F e]
  apply v w
  intro x j
  obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp j
  exact ⟨Finset.mem_image_of_mem _ (k x l).1,(k x l).2⟩

/-- An arbitrary subfamily of the children at one parent period.
The sum ranges over infinitely many children and all Taylor modes. -/
public theorem complete {h : ι → Edge} (a : Injective h) (t : ∀ i, period (h i).1 = p) :
    Summable (fun x : ι × ℕ ↦ mode (value (h x.1)) x.2) ∧
      (∑' x : ι × ℕ, mode (value (h x.1)) x.2) ≤ (Arithmetic.count p:ℝ) := by
  apply family_sum (Y:=value ∘ h) _
    (fun i ↦ value_analytic _) (fun i ↦ value_inside _)
  intro I
  apply Valence.relabel _ a
  apply valence
  intro e k
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
  exact t i

public abbrev Layer (p : ℕ) := {e : Edge // period e.1 = p}

public theorem whole (p : ℕ) :
    Summable (fun x : Layer p × ℕ ↦ mode (value x.1.val) x.2) ∧
      (∑' x : Layer p × ℕ, mode (value x.1.val) x.2) ≤ (Arithmetic.count p:ℝ) :=
  complete (h:=fun i : Layer p ↦ i.val) Subtype.val_injective (fun i ↦ i.property)

public theorem one_parent (U : ↑components) :
    Summable (fun x : Turn × ℕ ↦ mode (value (U,x.1)) x.2) ∧
      (∑' x : Turn × ℕ, mode (value (U,x.1)) x.2) ≤ (Arithmetic.count (period U):ℝ) :=
  complete (h:=fun v : Turn ↦ (U,v)) (fun _ _ l ↦ congrArg Prod.snd l) (fun _ ↦ rfl)

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
