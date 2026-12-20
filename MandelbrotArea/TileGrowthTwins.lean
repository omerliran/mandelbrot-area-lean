module

public import MandelbrotArea.TileGrowthMany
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
# Two persistent tiles in one finer level
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

public theorem Many.refine (s : InfiniteReturns c) (w : Many c t m i)
    (base : m = 1 ∨ HasLevel c m) :
    ∃ q U V, Level c q U V ∧ m < q ∧ m ∣ q ∧
      ∃ j k : Fin q, j ≠ k ∧
        (j.val%m = i ∧ t < width c q U j.val ∧ Many c t q j.val) ∧
        (k.val%m = i ∧ t < width c q U k.val ∧ Many c t q k.val) := by
  obtain ⟨N,a,F⟩ := w
  obtain ⟨q,Y,⟨U,V,h⟩,D⟩ := cofinal s (max m (2*N))
  have d : m ∣ q := base.elim (fun e ↦ by rw [e]; exact one_dvd _)
    (D m (le_max_left ..))
  have W : 2*N ≤ q := by omega
  have p := h.pos
  have A : ∃ᶠ n : ℕ in atTop, ∃ j k : Fin q, j ≠ k ∧
      ∃ P Q, Level c n P Q ∧ q ∣ n ∧
      n ≤ (2*N*q)*(((large c n P t).filter fun l ↦ l%m = i).filter fun l ↦ l%q = j.val).card ∧
      n ≤ (2*N*q)*(((large c n P t).filter fun l ↦ l%m = i).filter fun l ↦ l%q = k.val).card := by
    apply (F.and_eventually (divisibility s q)).mono
    rintro n ⟨⟨P,Q,g,R⟩,J⟩
    have Z := J q le_rfl ⟨U,V,h⟩ ⟨P,Q,g⟩
    obtain ⟨j,k,u,X,G⟩ := two_classes p g.pos Z W
      (fun _ H ↦ Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp H).1).1) R
    exact ⟨j,k,u,P,Q,g,Z,X,G⟩
  obtain ⟨j,H⟩ := frequently_exists.mp A
  obtain ⟨k,R⟩ := frequently_exists.mp H
  obtain ⟨n,u,P,Q,g,Z,X,G⟩ := R.exists
  obtain ⟨M,I,_⟩ := class_data h g Z d j X
  obtain ⟨L,J,_⟩ := class_data h g Z d k G
  refine ⟨q,U,V,h,by omega,d,j,k,u,⟨M,I,2*N*q,by positivity,?_⟩,
    ⟨L,J,2*N*q,by positivity,?_⟩⟩
  · apply R.mono
    rintro _ ⟨_,P,Q,g,Z,X,_⟩
    exact ⟨P,Q,g,(class_data h g Z d j X).2.2⟩
  · apply R.mono
    rintro _ ⟨_,P,Q,g,Z,_,G⟩
    exact ⟨P,Q,g,(class_data h g Z d k G).2.2⟩

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
