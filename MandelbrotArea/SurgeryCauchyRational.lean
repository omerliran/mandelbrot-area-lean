module

public import MandelbrotArea.SurgeryCauchyClass
public import MandelbrotArea.SurgeryCauchyVariation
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A sharp test for arbitrary finite combinations of Cauchy kernels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

variable {ι : Type*}

/-- Affine and simple-pole tests may be mixed independently in every class. -/
@[expose] public def query (c : ℂ) (I : Finset ι) (a b : ℕ → ℂ)
    (p w : ℕ → ι → ℂ) (j i : ℕ) :=
  a j + b j * critical i c + ∑ k ∈ I, p j k * (w j k-critical i c)⁻¹

@[expose] public def prediction (c t : ℂ) (q : ℕ) (I : Finset ι) (a b : ℕ → ℂ)
    (p w : ℕ → ι → ℂ) (j : ℕ) :=
  a j * profile c t q j + b j * location c t q j +
    ∑ k ∈ I, p j k * piece c t q j (w j k)

public theorem rational (s : InfiniteReturns c) (v : Level c q U V) (o : IsPrimitiveRoot t q)
    (I : Finset ι) (a b : ℕ → ℂ) (p w : ℕ → ι → ℂ)
    (h : ∀ j < q, ∀ k ∈ I, 5 ≤ ‖w j k‖)
    (u : ∀ i, ‖query c I a b p w (i%q) i‖ ≤ 1) :
    optimalCost c * (∑ j ∈ Finset.range q, ‖prediction c t q I a b p w j‖) ≤ 1 := by
  apply sharp s _ _ u
  intro δ N S L e y l j d
  have f : fiber q j (query c I a b p w j) =
      a j • fiber q j 1 + b j • fiber q j (fun i ↦ critical i c) +
      ∑ k ∈ I, p j k • fiber q j (fun i ↦ (w j k-critical i c)⁻¹) := by
    ext1 i
    by_cases r : i%q=j <;> simp [fiber,query,r,Finset.sum_apply]
  rw [f,map_add,map_add,map_smul,map_smul,masses s e y l v o d,
    positions s e y l v o d,map_sum,prediction]
  congr 1
  exact Finset.sum_congr rfl fun k m ↦ by
    rw [map_smul,class_value s e y l v o (h j d k m),smul_eq_mul]
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
