module

public import MandelbrotArea.SurgeryAttachmentMean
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
# A distance potential for individual roots of unity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Attachment

open RadialSum RadialSum.TracePair.Chebyshev

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


open Renorm.Visits.Punctures.Contacts Ramified.Landing.FullPull.Gap

@[expose] public def nearby_returns (c : ℂ) :=
  ∃ A B : ℝ, 1 ≤ B ∧ 0 < A ∧ ∃ᶠ n in atTop, Shielded c n B ∧
      Renorm.weights c n * proximity c n ≤ A * ‖critical n c‖^2

@[expose] public def carry (c : ℂ) (δ : ℝ) :=
  ∃ᶠ n in atTop, δ * Renorm.weights c n < ‖partialSum c (n+1)‖

public theorem carry_of_nearby_returns (s : InfiniteReturns c) (a : nearby_returns c) :
    ∃ δ > 0, carry c δ := by
  obtain ⟨_,_,b,d,j⟩ := a
  obtain ⟨δ,p,J⟩ := noncancellation b d
  refine ⟨δ,p,?_⟩
  by_contra h
  have l : ∀ᶠ n in atTop, ‖partialSum c (n+1)‖ ≤ δ * Renorm.weights c n := by
    simpa only [carry,not_frequently,not_lt] using h
  obtain ⟨n,⟨v,e⟩,u⟩ := (j.and_eventually (prefixes s p l)).exists
  obtain ⟨i,r,g⟩ := J s.exceptional_mem.2 v e
  exact g.not_ge (u i r)

@[expose] public def potential (c t : ℂ) := ∑' p, row c t p

public theorem response_value (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) :
    ‖response c t‖ = Real.exp (-potential c t) := by
  rw [response,Complex.norm_exp,potential,(gap_series s v b h).tsum_eq,neg_neg]
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility
