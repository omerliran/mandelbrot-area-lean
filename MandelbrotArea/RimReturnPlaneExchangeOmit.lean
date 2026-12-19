module

public import MandelbrotArea.RimReturnPlaneExchangeRelative
public import MandelbrotArea.RimReturnPlaneExchangePrefix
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
# Analyticity through the isolated pole after omitting its principal part
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {β₀ : ℕ → ℂ}

open FlightResponse (residueColumn squareColumn kernel)
@[expose] public def matrixTerm (c : ℂ) (k : ℕ) (β₀ : ℕ → ℂ) (i : ℕ) (z : ℂ) :=
  kernel (residueColumn c k β₀ i) (squareColumn c k i) (critical k c*z/critical i c)

@[expose] public def withoutPole (c : ℂ) (k i n : ℕ) (β₀ : ℕ → ℂ) (z : ℂ) :=
  (∑ l ∈ (Finset.range n).erase i, matrixTerm c k β₀ l z) +
    (2/z^2+(critical k c/critical n c)/z)

public lemma omit_analytic (s : InfiniteReturns c) (u : Single c k i j σ)
    (e : r < σ) (l : n ≤ j) (β₀ : ℕ → ℂ) :
    AnalyticOnNhd ℂ (withoutPole c k i n β₀) (closedBall (Moment.point c k i) r) := by
  intro z m
  have v := (mem_closedBall.mp m).trans_lt e
  have q : z ≠ 0 := fun w ↦ by
    rw [w,dist_zero_left] at v
    exact v.not_ge u.1
  apply AnalyticAt.add _ ((analyticAt_const.div (analyticAt_id.pow 2)
    (pow_ne_zero 2 q)).add (analyticAt_const.div analyticAt_id q))
  apply Finset.analyticAt_fun_sum
  intro y k₀
  obtain ⟨d,t⟩ := Finset.mem_erase.mp k₀
  have P := u.2 y ((Finset.mem_range.mp t).trans_le l) d
  have A : z-Moment.point c k y ≠ 0 := sub_ne_zero.mpr fun h ↦ v.not_ge (h.symm ▸ P)
  unfold matrixTerm
  rw [convert_pair _ _ (s.no_center y) (s.no_center k)]
  exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
    (pow_ne_zero 2 A)).add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) A)

public lemma omitted (s : InfiniteReturns c) (g : Chain c n β₀) (k i : ℕ) (z : ℂ) :
    Moment.corrected c k (form c n β₀) (rate c n) z - withoutPole c k i n β₀ z =
      if i < n then matrixTerm c k β₀ i z else 0 := by
  rw [Moment.corrected,FlightResponse.form_identity s g,FlightResponse.polesAt,
    withoutPole,add_sub_add_right_eq_sub]
  split
  next h => exact sub_eq_of_eq_add (Finset.add_sum_erase _ (fun l ↦ matrixTerm c k β₀ l z)
      (Finset.mem_range.mpr h)).symm
  next h =>
    rw [Finset.erase_eq_of_notMem (by simpa using h)]
    exact sub_self _

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
