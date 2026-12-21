module

public import MandelbrotArea.CubicShiftCost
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
# The first two isolated visits must both have small rates
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shift

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

variable {𝒰 : Ultrafilter ι}
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}

@[expose] public def Small (c : ℂ) (B T R : ℝ) (N : ℕ) (ε δ : ℝ) :=
  ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < δ → Shielded c k B →
    i < j → j ≤ k → ‖x‖ ≤ T → (Moment.visits c k j x R).card ≤ N →
    dist (Moment.point c k i) x ≤ δ → dist (Moment.point c k j) x ≤ δ →
    cost c k i < ε ∧ cost c k j < ε

public lemma previous (E : Small c B T R N ε δ) (h : ‖critical k c‖ < δ) (s : Shielded c k B)
    (z : ‖x‖ ≤ T) (p : δ ≤ R) (v : n ≤ k) (q : (Moment.visits c k n x R).card ≤ N+1)
    (y : n ∈ Moment.visits c k n x δ) (a : i < j) (b : j < n)
    (w : i ∈ Moment.visits c k n x δ) (u : j ∈ Moment.visits c k n x δ) :
    cost c k i < ε ∧ cost c k j < ε :=
  E h s a (b.le.trans v) z (decrement b ((mem_visits.mp y).2.trans p) q)
    (mem_visits.mp w).2 (mem_visits.mp u).2

public lemma shrink (E : Small c B T R N ε δ) (u : r ≤ δ) : Small c B T R N ε r :=
  fun h s a b x q w y ↦ E (h.trans_le u) s a b x q (w.trans u) (y.trans u)

/-- The special case of two visits with no third visit to a larger
disk through the second one. -/
public theorem two (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ Small c B T R 2 ε d := by
  by_contra! F
  apply f
  apply Ordered.Bridge.coverage (N:=2) s b t p
  intro a h
  obtain ⟨r,P,A⟩ := Shield.squeeze s f b t (mul_pos h u)
  let d := min a (min r R)
  have D : 0 < d := lt_min h (lt_min P p)
  have Z := F d D
  unfold Small at Z
  push Not at Z
  obtain ⟨k,i,j,x,v,G,m,l,y,Y,U,V,W⟩ := Z
  have J : d ≤ R := (min_le_right ..).trans (min_le_right ..)
  have M : d ≤ r := (min_le_right ..).trans (min_le_left ..)
  have Q : d ≤ a := min_le_left ..
  refine ⟨k,v.trans_le Q,G,i,j,x,m,l,y,Y,U.trans Q,V.trans Q,?_⟩
  intro o O n N₀ z
  have eq : Moment.visits c k j x R = {i,j} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset
      (mem_visits.mpr ⟨m.le,U.trans J⟩) (Finset.singleton_subset_iff.mpr
        (mem_visits.mpr ⟨le_rfl,V.trans J⟩))) ?_).symm
    simpa [m.ne] using Y
  rw [eq] at O N₀
  simp only [Finset.mem_insert,Finset.mem_singleton] at O N₀
  obtain ⟨rfl,rfl⟩ : o=i ∧ n=j := by omega
  have E := A G l y (mem_visits.mpr ⟨m.le,U.trans M⟩) (mem_visits.mpr ⟨le_rfl,V.trans M⟩) z
  have C : ε ≤ proximity c k * scaleRate c o n := by
    rw [scaleRate,mul_max_of_nonneg _ _ (proximity_pos s.exceptional_mem.2 k).le]
    exact le_max_iff.mpr ((le_or_gt ε (cost c k o)).imp_right W)
  apply le_of_mul_le_mul_left _ (proximity_pos s.exceptional_mem.2 k)
  rw [mul_left_comm _ a]
  exact E.le.trans (mul_le_mul_of_nonneg_left C h.le)
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
