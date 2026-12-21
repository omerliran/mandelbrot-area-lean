module

public import MandelbrotArea.TraceWideFull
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# At most two sheets under the one-visit test
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}


public lemma no_three (s : Single c x h) (y₀ : Single c y h)
    (p : Confined c x (depth h)) (q : Confined c y (depth h)) (t : Confined c w (depth h))
    (a : dist x z < radius h) (b : dist y z < radius h) (d : dist w z < radius h)
    (g : x ≠ y) (v : x ≠ w)
    (r : (quad c)^[depth h] x = (quad c)^[depth h] y)
    (l : (quad c)^[depth h] x = (quad c)^[depth h] w) : y = w := by
  obtain ⟨i,I,F,A,B⟩ := merge le_rfl p q a b g r
  obtain ⟨j,J,G,D,_⟩ := merge le_rfl p t a d v l
  have ij := s.unique I J A D
  subst j
  have Z := neg_injective (F.symm.trans G)
  by_contra f
  obtain ⟨k,K,_,U,_⟩ := merge I.le q t b d f Z
  exact K.ne (y₀.unique (K.trans I) I U B)

public theorem two (S : Finset ℂ)
    (p : ∀ x ∈ S, Single c x h ∧ Confined c x (depth h) ∧ dist x z < radius h ∧
      (quad c)^[depth h] x = w) : S.card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with v|⟨x,a⟩
  · simp [v]
  by_cases l : ∃ y ∈ S, x ≠ y
  · obtain ⟨y,b,g⟩ := l
    obtain ⟨p₁,P,A,X⟩ := p _ a
    obtain ⟨p₂,Q,B,Y⟩ := p _ b
    refine (Finset.card_le_card (show S ⊆ {x,y} from ?_)).trans Finset.card_le_two
    intro t k
    obtain ⟨_,T,D,W⟩ := p _ k
    by_cases o : x = t
    · simp [o]
    have f := no_three p₁ p₂ P Q T A B D g o (X.trans Y.symm) (X.trans W.symm)
    simp [f]
  push Not at l
  exact (Finset.card_le_card (show S ⊆ {x} from fun y m ↦
    Finset.mem_singleton.mpr (l y m).symm)).trans (by simp)
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
