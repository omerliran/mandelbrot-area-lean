module

public import MandelbrotArea.RimReturnPlaneFlightGlobal
public import MandelbrotArea.RimReturnPlaneFlightShort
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
# An interval of clear radii for every return time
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
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
public theorem interval (g : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) (p : 0 < δ) (w : δ ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {k : ℕ} {x : ℂ}, GapAt c k (δ/8) (Γ (δ/8)) →
      closedBall x δ ⊆ patch c k (1/δ) →
      ∃ a ∈ Icc (δ/2) δ, ∀ t ∈ Icc a (a+d), t ∈ Icc (δ/2) δ ∧
        ∀ z ∈ sphere x t, Room c k (fun _ _ ↦ True) z d := by
  have u : 0 < δ/8 := by positivity
  have e := g _ u (by linarith only [w])
  let d := min (δ/8) (Γ (δ/8)/2)
  have q : 0 < d := lt_min u (half_pos e)
  have M : d ≤ δ/8 := min_le_left _ _
  have L : d ≤ δ := by linarith only [M,p]
  refine ⟨d,q,?_⟩
  intro c k x h Y
  have i : ‖x‖ ≤ 1/δ := (Y (mem_closedBall_self p.le)).1
  have D : ‖x‖+δ/2 ≤ 1/(δ/8) := by
    rw [le_div_iff₀ u]
    rw [le_div_iff₀ p] at i
    linarith only [mul_le_mul_of_nonneg_right w p.le,w,i]
  obtain ⟨a,b,U⟩ := h _ _ (half_pos p).le D
  refine ⟨a,⟨b.1,by linarith only [b.2,p]⟩,?_⟩
  intro t v
  have N : t ≤ δ := by linarith only [b.2,v.2,M,p]
  refine ⟨⟨b.1.trans v.1,N⟩,?_⟩
  intro z k₀
  have R := mem_sphere.mp k₀
  have A := room (Y (mem_closedBall.mpr (R.le.trans N)))
  refine ⟨L.trans A.1,A.2.1.trans (one_div_le_one_div_of_le q L),?_⟩
  intro _ _ j _
  let y := critical j c/critical k c
  have J : d ≤ Γ (δ/8)/2 := min_le_right _ _
  rcases le_abs.mp (show Γ (δ/8) ≤ |dist y x - a| from U j) with n|n
  · linarith only [dist_triangle y z x,R,n,v.2,J]
  linarith only [n,R,v.1,J,q,dist_triangle z y x,dist_comm z y]

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
