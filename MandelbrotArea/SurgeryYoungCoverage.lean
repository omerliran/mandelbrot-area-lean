module

public import MandelbrotArea.SurgeryYoungTarget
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
# Coverage from uniform interval bounds and the obstruction at low times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

@[expose] public def Ready (c : ℂ) (n : ℕ) (K τ δ B : ℝ) :=
  ∃ R L, Target c n R L B ∧ Test c n R L K τ δ

public theorem coverage (t : 0 ≤ K) (l : 0 ≤ τ) (q : 2*τ^2 < 1) (b : 1 ≤ B) :
    ∃ δ > 0, ∀ {c : ℂ}, InfiniteReturns c →
      (∃ᶠ n in atTop, Ready c n K τ δ B) → Ample c := by
  obtain ⟨δ,ρ,d,p,U⟩ := tube t l q
  refine ⟨δ,d,?_⟩
  intro c s h
  have thin : ρ ≤ 1/8 := by
    obtain ⟨n,R,L,H,Y⟩ := h.exists
    exact (U s H.unit_pos Y).thin
  have w : 1 ≤ 12*B/ρ := (le_div_iff₀ p).mpr (by linarith only [b,thin])
  apply Shadow.windows s.exceptional_mem.2 w
  refine frequently_atTop.mpr fun N ↦ ?_
  obtain ⟨n,a,R,L,H,Y⟩ := frequently_atTop.mp h N
  obtain ⟨V,v⟩ := H.window (U s H.unit_pos Y) s b
  exact ⟨n+1,Nat.le_succ_of_le a,V,L,v⟩

public theorem universal :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {K τ : ℝ}, 0 ≤ K → 0 ≤ τ → 2*τ^2 < 1 →
      ∃ δ > 0, ∀ {c : ℂ}, InfiniteReturns c → ¬ Ample c →
        ∃ᶠ n in atTop, Low c B (n+1) ∧
          (∃ L, Target c n (‖critical n c‖/‖dyn c n‖) L B ∧ L ≤ 2*proximity c n) ∧
          ∀ R L, Target c n R L B → ¬ Test c n R L K τ δ := by
  obtain ⟨B,b,U⟩ := frequent_low
  refine ⟨B,b,?_⟩
  intro K τ t l q
  obtain ⟨δ,d,H⟩ := coverage t l q b
  refine ⟨δ,d,?_⟩
  intro c s f
  have y : ∀ᶠ n in atTop, ¬ Ready c n K τ δ B :=
    not_frequently.mp (mt (H s) f)
  have h : ∃ᶠ n in atTop, Low c B (n+1) := by
    refine frequently_atTop.mpr fun k ↦ ?_
    obtain ⟨_ | n,e,w⟩ := frequently_atTop.mp (U c s) (k+1)
    · omega
    exact ⟨n,Nat.le_of_succ_le_succ e,w⟩
  exact (h.and_eventually y).mono fun n a ↦
    ⟨a.1,target s a.1,fun R L x Y ↦ a.2 ⟨R,L,x,Y⟩⟩
end Young

end
end MandelbrotArea.Periods.Surgery
