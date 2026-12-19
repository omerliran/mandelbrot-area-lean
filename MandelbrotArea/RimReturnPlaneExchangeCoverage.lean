module

public import MandelbrotArea.RimReturnPlaneExchangeCluster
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
# Coverage from local visit counts, motion and inverse returns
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

/-- Only visits in the chosen small disk, through the later visit, are counted. -/
@[expose] public def Slow (c : ℂ) (B T M R : ℝ) (J : ℕ) (Γ : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k i j : ℕ, ∃ x : ℂ, ‖critical k c‖ < ε ∧ Shielded c k B ∧
    Rings c k M Γ ∧ i < j ∧ j ≤ k ∧ ‖x‖ ≤ T ∧ (Moment.visits c k j x R).card ≤ J ∧
    dist (Moment.point c k i) x ≤ ε ∧ dist (Moment.point c k j) x ≤ ε ∧
    ∀ l ∈ Moment.visits c k j x R, ∀ n ∈ Moment.visits c k j x R, l < n →
      ‖velocity c l - velocity c n‖ ≤ ε*scaleRate c l n

public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (m : 1 ≤ M) (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (p : 0 < R) (w : Slow c B T M R N Γ) : Ample c := by
  by_contra v
  obtain ⟨r,ε,θ,y,z,_,i,V⟩ := Exchange.cluster s v b t m q N (lt_min p one_pos) (min_le_right _ _)
  let d := min r (min ε (θ/2))
  have a : d ≤ r := min_le_left _ _
  have h : d ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have D : d < θ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self i)
  have u : 0 < d := lt_min y (lt_min z (half_pos i))
  obtain ⟨k,i,j,x,H,Y,A,o,g,f,B₀,l₀,j₀,P⟩ := w d u
  have E : Moment.visits c k j x (min R 1) ⊆ Moment.visits c k j x R :=
    fun _ e ↦ mem_visits.mpr ⟨(mem_visits.mp e).1,(mem_visits.mp e).2.trans (min_le_left _ _)⟩
  obtain ⟨n,N,m,M,L,U,Q⟩ := V (H.trans_le a) Y A o g f
    ((Finset.card_le_card E).trans B₀) (l₀.trans h) (j₀.trans h)
  have C := P n (E N) m (E M) L
  have e := pos_of_mul_pos_right ((norm_pos_iff.mpr (sub_ne_zero.mpr Q)).trans_le C) u.le
  exact (mul_lt_mul_of_pos_right D e).not_ge (U.trans C)

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
