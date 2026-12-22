module

public import MandelbrotArea.FoldResidueRadius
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
# Attainment of the best separation outside central residues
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

public theorem separation_attained (s : InfiniteReturns c) (h : Level c q U V₀) :
    (∃ x ∈ rest c q, ∃ y ∈ orbitSet c, ‖x+y‖ = separation c q) ∧
      Fence c q (separation c q) ∧ 0 < separation c q ∧
      ∀ r, Fence c q r → r ≤ separation c q := by
  obtain ⟨_,C,_,N⟩ := parts s h.period
  have P := (C.prod (orbitSet_compact s)).image (continuous_fst.add continuous_snd).norm
  obtain ⟨b,D⟩ := P.exists_isLeast ((N.prod ⟨_,start_mem c 0⟩).image _)
  have e : separation c q = b := D.csInf_eq
  rw [e]
  obtain ⟨⟨x,y⟩,⟨X,Y⟩,w⟩ := D.1
  change ‖x+y‖=b at w
  have J (r) (G : Fence c q r) : r ≤ b := w ▸ (fence_iff s).mp G x X y Y
  obtain ⟨r,t,A⟩ := fences s h
  exact ⟨⟨x,X,y,Y,w⟩,(fence_iff s).mpr fun x X y Y ↦
    D.2 ⟨(x,y),⟨X,Y⟩,rfl⟩,t.trans_le (J r A),J⟩
end FoldResidue
end
end MandelbrotArea.Periods
