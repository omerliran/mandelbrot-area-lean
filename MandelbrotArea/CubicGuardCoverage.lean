module

public import MandelbrotArea.CubicGuardInverses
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

/-!
# A return-speed alternative and coverage from one later logarithmic derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Surgery.FlightPressure.Chart.Plane.Punctured.Moment
open Punctures.Contacts
variable {T θ ω : ℝ}

/-- If bounded-derivative returns are polynomially fast, no shielding,
derivative slope or moment assumption has to be added to obtain these
windows. All later comparable visits use their own center distances. -/
public theorem alternative (s : InfiniteReturns c) :
    Ample c ∨
    (∀ q : ℕ, 0 < q → ∀ K T : ℝ,
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → T < cost c q n) ∨
    ∃ B L A δ ω : ℝ, 1 ≤ B ∧ 2048 ≤ L ∧ 1 ≤ A ∧ 0 < δ ∧ 0 ≤ ω ∧
      ∀ T η : ℝ, 1 ≤ T → 0 < η →
        ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → ∃ᶠ k in atTop,
          ‖critical k c‖ < r ∧ Regular c B L A δ ω k ∧
          ∀ i j n : ℕ, i < j → j ≤ n → n ≤ k →
            ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical n c‖ ≤ T*‖critical k c‖ →
            dist (critical j c) (critical i c) ≤ ε*‖critical k c‖ →
            proximity c n * ‖rate c n‖ < η := by
  by_cases f : Ample c
  · exact Or.inl f
  by_cases y : Timely c
  · obtain ⟨B,L,A,δ,ω,b,u,a,d,w,V,F⟩ := moments s y
    obtain ⟨N,h⟩ := exists_nat_gt (4+3*ω)
    obtain ⟨K,_,G⟩ := F (N+1) (by push_cast;linarith)
    refine Or.inr (Or.inr ⟨B,L,A,δ,ω,b,u,a,d,w,?_⟩)
    intro T η t p
    obtain ⟨ε,q,J⟩ := quiet s f b t N (le_max_left 1 K) p
    refine ⟨ε,q,fun r g ↦ (V _ (lt_min g q)).mono ?_⟩
    rintro k ⟨x,z⟩
    exact ⟨x.trans_le (min_le_left ..),z,fun _ _ _ ↦ J (x.trans_le (min_le_right ..)) z.shield
      ((G k z).trans (le_max_right ..))⟩
  exact Or.inr (Or.inl (slow y))

public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (N : ℕ) (k₀ : 1 ≤ K) (a₀ : 0 < η)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k i j n : ℕ, ‖critical k c‖ < ε ∧ Gap.Shielded c k B ∧
      High.energy c k (N+1) ≤ K ∧ i < j ∧ j ≤ n ∧ n ≤ k ∧
      ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖critical n c‖ ≤ T*‖critical k c‖ ∧
      dist (critical j c) (critical i c) ≤ ε*‖critical k c‖ ∧
      η ≤ proximity c n * ‖rate c n‖) : Ample c := by
  by_contra f
  obtain ⟨ε,q,J⟩ := quiet s f b t N k₀ a₀
  obtain ⟨k,i,j,n,u,H,E,l,m,o,X,Y,Z,D⟩ := h ε q
  exact D.not_gt (J u H E l m o X Y Z)
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
