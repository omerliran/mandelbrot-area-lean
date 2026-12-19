module

public import MandelbrotArea.RimReturnPlaneFlightScarcity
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

/-!
# Distance gaps exclude every nearly fixed disk at a recurring scale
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
open Rescaling.Span
variable {α₀ β₀ γ₀ : ℝ}

public theorem no_flat (s : InfiniteReturns c) (e : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    NoFlat c (fun o d k ↦ GapAt c k (width o d) (Γ (width o d))) := by
  intro d o p w
  let t := min (1/(1+‖o‖)) (d/1000000000)
  have u : 0 < t := by unfold t; positivity
  have j : ‖o‖ ≤ 1/t :=
    ((show ‖o‖ ≤ 1+‖o‖ by linarith).trans
      ((le_one_div (by positivity) u).mpr (min_le_left _ _)))
  have b : t ≤ 1 := (min_le_left _ _).trans (one_div_le_one_div_of_le one_pos
    (le_add_of_nonneg_right (norm_nonneg o)) |>.trans (by norm_num))
  let α := min (1/1024) (min (Γ t/2048) (d/4000000000))
  have g := e t u b
  have q : 0 < α := by unfold α; positivity
  have A : 1024*α ≤ 1 := by linarith only [show α ≤ 1/1024 from min_le_left _ _]
  have D : 4*α ≤ d/1000000000 := by
    linarith only [show α ≤ d/4000000000 from (min_le_right _ _).trans (min_le_right _ _)]
  have P : 2048*α ≤ Γ t := by
    linarith only [show α ≤ Γ t/2048 from (min_le_right _ _).trans (min_le_left _ _)]
  obtain ⟨θ,l,F⟩ := hull (2*(‖o‖+t)) q A D
  refine ⟨θ/d,by positivity,?_⟩
  intro k n h n₀ J
  change GapAt c k t (Γ t) at h
  obtain ⟨R,m,U⟩ := h 0 ‖o‖ (norm_nonneg _) (by simpa using j)
  let v := critical k c
  have r : 0 < ‖v‖ := norm_pos_iff.mpr (s.no_center k)
  have i := ((p.trans_le w).trans_le m.1)
  obtain ⟨y,H,X⟩ := circle_disk p r w m.1
    (m.2.trans (add_le_add le_rfl (min_le_right _ _))) J
  refine F (Real.sqrt_pos_of_pos r) n₀ X (isPreconnected_sphere (by simp) _ _) H ?_ ?_
    (Circuit.fills (mul_pos r i) (Subset.refl _))
  · intro z a
    rw [mem_closedBall,Real.sq_sqrt r.le]
    linarith only [dist_triangle_right z y 0,mem_sphere.mp a,mem_sphere.mp H,
      mul_le_mul_of_nonneg_left m.2 r.le]
  intro z M _
  exact sweep_out v R (by simpa only [dist_zero_right] using U) (s.no_center k) z M n P

public theorem all_times (s : InfiniteReturns c)
    (e : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    Separated c (fun o d k ↦ GapAt c k (width o d) (Γ (width o d))) (fun _ _ ↦ True) :=
  unlimited s (no_flat s e)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
