module

public import MandelbrotArea.FoldResidueTerminal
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
# Comparison across levels that suffices for a Hölder inverse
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

/-- At a sufficiently high level there need only be one higher
period with a suitable lower bound outside its central tile. -/
@[expose] public def Bridges (c : ℂ) (k : ℕ) (ε : ℝ) :=
  ∀ᶠ q : ℕ in atTop, ∀ U V, Level c q U V →
    ∃ A p r, Peak c q A ∧ q < p ∧ (∃ W Z, Level c p W Z) ∧ Fence c p r ∧ ε*A^k ≤ r

public theorem obstruction (s : InfiniteReturns c) (w : ∀ δ : ℝ, 0 < δ → ¬ Tail c k δ)
    (e : 0 < ε) :
    ∃ᶠ q : ℕ in atTop, (∃ U V, Level c q U V) ∧
      ∀ A, Peak c q A → ∀ p > q, ∀ W Z, Level c p W Z → ∀ r, Fence c p r → r < ε*A^k := by
  refine frequently_atTop.2 fun N ↦ ?_
  obtain ⟨q,l,b,_,H,K⟩ := terminal s w e N
  exact ⟨q,b,H.1,fun _ t p u _ _ v _ f ↦ lt_of_not_ge fun J ↦ K p u (H.pass e t v f J)⟩

public theorem Bridges.sufficient (z : Bridges c k ε) (s : InfiniteReturns c) (e : 0 < ε) :
    ∃ δ, 0 < δ ∧ Tail c k δ := by
  by_contra! w
  obtain ⟨q,⟨⟨U,V,h⟩,g⟩,Z⟩ := ((obstruction s w e).and_eventually z).exists
  obtain ⟨A,p,r,t,b,⟨W,Y,H⟩,f,L⟩ := Z U V h
  exact L.not_gt (g A t p b W Y H r f)
end FoldResidue
end
end MandelbrotArea.Periods
