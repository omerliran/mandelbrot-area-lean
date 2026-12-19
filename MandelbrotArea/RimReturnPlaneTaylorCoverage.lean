module

public import MandelbrotArea.RimReturnPlaneTaylorFloor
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
# A sufficient test using relative parameter velocities on shallow returns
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
open FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {g₀ g₁ : ℕ → ℂ}
variable {ω : ℝ}

/-- Neither a terminal derivative bound nor a separation condition
on the original pair is assumed. -/
public theorem power_cluster (s : InfiniteReturns c) (v : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (k₀ : 1 ≤ K) (u : 0 ≤ ω) (p : 0 < R) :
    ∃ r ε θ : ℝ, 0 < r ∧ 0 < ε ∧ 0 < θ ∧
      ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < r → Shielded c k B →
      VariableDisk.Slope c k K ω → i < j → j ≤ k → ‖x‖ ≤ T →
      dist (point c k i) x ≤ ε → dist (point c k j) x ≤ ε → moves c k j x R θ := by
  obtain ⟨N,h⟩ := exists_nat_gt (4+3*ω)
  have q : 4+3*ω < ((N+1:ℕ):ℝ) := by push_cast; linarith
  obtain ⟨δ,d,F⟩ := power_floor b k₀ u
  obtain ⟨C,a,G⟩ := power_energy b k₀ u q
  obtain ⟨r,ε,θ,y,z,x,V⟩ := cluster s v b t d N a p
  exact ⟨r,ε,θ,y,z,x,fun w m f ↦ V w m (F s m f) (G s m f)⟩

/-- Two visits converge to one normalized value, and all earlier
visits in a fixed neighborhood move slowly relative to the terminal
logarithmic derivative. -/
@[expose] public def SlowCluster (c : ℂ) (B T K ω R : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k i j : ℕ, ∃ x : ℂ, ‖critical k c‖ < ε ∧ Shielded c k B ∧
    VariableDisk.Slope c k K ω ∧ i < j ∧ j ≤ k ∧ ‖x‖ ≤ T ∧
    dist (point c k i) x ≤ ε ∧ dist (point c k j) x ≤ ε ∧
    ∀ l ∈ visits c k j x R, ∀ n ∈ visits c k j x R, l < n →
      ‖velocity c l - velocity c n‖ ≤ ε*‖rate c k‖

public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (k₀ : 1 ≤ K) (u : 0 ≤ ω) (p : 0 < R) (w : SlowCluster c B T K ω R) : Ample c := by
  by_contra v
  obtain ⟨r,ε,θ,y,z,q,V⟩ := power_cluster s v b t k₀ u p
  let d := min r (min ε (θ/2))
  have a : d ≤ r := min_le_left _ _
  have h : d ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have D : d < θ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self q)
  obtain ⟨k,i,j,x,H,Y,A,o,g,f,m,l,P⟩ := w d (lt_min y (lt_min z (half_pos q)))
  obtain ⟨n,N,m,M,L,U,Q⟩ := V (H.trans_le a) Y A o g f (m.trans h) (l.trans h)
  have C := P n N m M L
  have e := pos_of_mul_pos_right ((norm_pos_iff.mpr (sub_ne_zero.mpr Q)).trans_le C)
    (by unfold d; exact (lt_min y (lt_min z (half_pos q))).le)
  exact (mul_lt_mul_of_pos_right D e).not_ge (U.trans C)

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
