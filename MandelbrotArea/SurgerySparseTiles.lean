module

public import MandelbrotArea.SurgerySparseClearance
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
# Uniform control of neighborhoods of tiles and wandering components
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


open DiameterGrowth
variable {U V S : Set ℂ}

/-- The threshold in time is independent of the level. A single
positive radius per level works simultaneously for all of its tiles. -/
public theorem tiles (s : InfiniteReturns c) (p : 0 < ε) :
    ∃ L > 0, ∃ N : ℕ, ∀ q ≥ L, ∀ U V : Set ℂ, Level c q U V →
      ∃ r > (0:ℝ), ∀ n ≥ N, ∀ j < q, ∀ I : Finset ℕ,
      (∀ i ∈ I, i ≤ n ∧ ∃ x ∈ tile c q U j, dist (critical i c) x ≤ r) →
      ∑ i ∈ I, ‖dyn c i‖⁻¹ ≤ ε * Renorm.weights c n := by
  obtain ⟨L,o,G⟩ := sparse s p
  obtain ⟨N,b⟩ := eventually_atTop.mp G
  refine ⟨L,o,N,?_⟩
  intro q v U V h
  obtain ⟨r,w,R⟩ := clearance s h
  refine ⟨r,w,fun n f j u I d ↦ b n f I ?_ (fun i e ↦ (d i e).1)⟩
  intro i a k m l
  obtain ⟨x,P,J⟩ := (d i a).2
  obtain ⟨y,Q,K⟩ := (d k m).2
  have e : k ≡ i [MOD q] := Nat.ModEq.add_right_cancel' 1
    ((R k j u y Q K).trans (R i j u x P J).symm)
  exact (Nat.add_le_add_left v i).trans (le_of_not_gt fun t ↦ l.not_ge (e.le_of_lt_add t))

/-- Uniform control of neighborhoods of whole connected subsets
of the intersection of all renormalization towers. -/
public theorem continua (s : InfiniteReturns c) (p : 0 < ε) :
    ∃ r > (0:ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ, S ⊆ core c → IsPreconnected S →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ n ∧ ∃ x ∈ S, dist (critical i c) x ≤ r) →
        ∑ i ∈ I, ‖dyn c i‖⁻¹ ≤ ε * Renorm.weights c n := by
  obtain ⟨L,_,N,G⟩ := tiles s p
  obtain ⟨q,v,U,V,h⟩ := frequently_atTop.mp (infinite_iff.mp s) L
  obtain ⟨r,w,R⟩ := G q v U V h
  refine ⟨r,w,?_⟩
  filter_upwards [eventually_ge_atTop N] with n f S C b I d
  rcases I.eq_empty_or_nonempty with rfl|⟨i,l⟩
  · rw [Finset.sum_empty]
    exact (mul_pos p (Renorm.weights_pos _ _)).le
  obtain ⟨x,P,_⟩ := (d i l).2
  obtain ⟨j,u,m⟩ := C P _ _ _ h
  refine R _ f j u I ?_
  intro k y
  obtain ⟨t,a,B,J⟩ := d k y
  obtain ⟨e,g,o⟩ := C B _ _ _ h
  have E := same_label s h C b u g P B m o
  exact ⟨t,a,E.symm ▸ o,J⟩
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
