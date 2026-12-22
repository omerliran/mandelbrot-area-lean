module

public import MandelbrotArea.FoldResidueFence
import Mathlib.Tactic.TFAE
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Attainment of the central radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

@[expose] public def radius (c : ℂ) (q : ℕ) :=
  sSup ((fun x ↦ ‖x‖) '' phase c q)

@[expose] public def separation (c : ℂ) (q : ℕ) :=
  sInf ((fun p : ℂ × ℂ ↦ ‖p.1+p.2‖) '' (rest c q ×ˢ orbitSet c))

public theorem radius_attained (s : InfiniteReturns c) (t : 1 < q) :
    (∃ x ∈ phase c q, ‖x‖ = radius c q) ∧ Peak c q (radius c q) ∧
      0 < radius c q ∧ ∀ A, Peak c q A → radius c q ≤ A := by
  obtain ⟨C,_,N,_⟩ := parts s t
  obtain ⟨a,g⟩ := (C.image continuous_norm).exists_isGreatest (N.image _)
  have e : radius c q = a := g.csSup_eq
  have P : Peak c q a := peak_iff.mpr fun x X ↦ g.2 ⟨x,X,rfl⟩
  have v : q ∣ q-1+1 := by rw [Nat.sub_add_cancel t.le]
  rw [e]
  obtain ⟨x,X,a'⟩ := g.1
  exact ⟨⟨x,X,a'⟩,P,(norm_pos_iff.mpr (s.no_center _)).trans_le (P _ v),
    fun A b ↦ a' ▸ (peak_iff.mp b x X)⟩
end FoldResidue
end
end MandelbrotArea.Periods
