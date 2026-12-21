module

public import MandelbrotArea.SurgeryAttachmentHead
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
# Uniform finite high-period sums at most angles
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


public lemma late (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1)
    (x : (∑ p ∈ Finset.range m, row c t p) ≤ A)
    (y : R+A < potential c t) :
    ∀ᶠ N in atTop, R < ∑ j ∈ Finset.range N, row c t (m+j) := by
  have f : HasSum (row c t) (potential c t) :=
    (gap_series s v b h).summable.hasSum
  obtain ⟨l,g⟩ := eventually_atTop.mp (f.tendsto_sum_nat.eventually_const_lt y)
  filter_upwards [eventually_ge_atTop l] with N z
  have e := g (m+N) (z.trans (Nat.le_add_left _ _))
  rw [Finset.sum_range_add] at e
  linarith

public theorem high_periods (s : InfiniteReturns c) (a : nearby_returns c)
    (m : ℕ) (R : ℝ) (e : 0 < ε) :
    ∃ L > 0, ∀ q ≥ L, ∀ U V, Level c q U V → ∀ t : ℂ, IsPrimitiveRoot t q →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ q * ε ∧
      ∀ᶠ N in atTop, ∀ k ∈ Finset.range q, k ∉ E →
        R < ∑ j ∈ Finset.range N, row c (t^k) (m+j) := by
  obtain ⟨δ,d,h⟩ := carry_of_nearby_returns s a
  obtain ⟨A,u⟩ := head_bound (repelling s) m
  obtain ⟨L,l,f⟩ := density s d h (R+A) e
  refine ⟨L,l,?_⟩
  intro q i U V v t b
  refine ⟨exceptions c t q (R+A), f q i U V v t b, (Finset.eventually_all _).mpr ?_⟩
  intro k r
  by_cases j : k ∈ exceptions c t q (R+A)
  · exact Eventually.of_forall fun _ v ↦ (v j).elim
  have y : R+A < potential c (t^k) := lt_of_not_ge fun z ↦ j (Finset.mem_filter.mpr ⟨r,z⟩)
  have B : ‖t^k‖ = 1 := by rw [norm_pow,b.norm'_eq_one v.pos.ne',one_pow]
  have H : (t^k)^q = 1 := by rw [pow_right_comm,b.pow_eq_one,one_pow]
  exact (late s v B H (u _ B.le) y).mono fun _ g _ ↦ g
end Phase.Attachment

end
end MandelbrotArea.Periods.Susceptibility
