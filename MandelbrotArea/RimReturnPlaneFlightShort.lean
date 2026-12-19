module

public import MandelbrotArea.RimReturnPlaneFlightFinite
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
# A failed short inverse estimate supplies a return with bounded derivative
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
variable {allowed : ℕ → ℕ → Prop}

/-- This comparison does not need any orbit avoidance set. -/
@[expose] public def Good (c : ℂ) (k : ℕ) (allowed : ℕ → ℕ → Prop) (z : ℂ) (r : ℝ) :=
  ∀ x ∈ closedBall (critical k c*z) (‖critical k c‖*r), ∀ n : ℕ, 0 < n → allowed k n →
    (quad c)^[n] x ∈ closedBall (critical k c*z) (‖critical k c‖*r) →
    10^20 ≤ ‖deriv ((quad c)^[n]) x‖ ∧
      ∃ g, Lift c g ((quad c)^[n] x) n (‖critical k c‖*r) ∧ g ((quad c)^[n] x) = x

@[expose] public def Short (c : ℂ) (k : ℕ) := Good c k (fun k n ↦ n ≤ k)

@[expose] public def Room (c : ℂ) (k : ℕ) (allowed : ℕ → ℕ → Prop) (z : ℂ) (δ : ℝ) :=
  δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1/δ ∧ ∀ n, allowed k n → ∀ j < n, δ ≤ dist (critical j c/critical k c) z

public lemma room (m : z ∈ patch c k (1/δ)) : Room c k (fun k n ↦ n ≤ k) z δ := by
  have W := Moment.window_iff.mp m
  simp only [TestedOn,Dry,one_div_one_div] at W
  exact ⟨W.1,W.2.1,fun _ l _ v ↦ W.2.2 _ (v.le.trans l)⟩

public lemma failed (s : InfiniteReturns c) (p : 0 < δ) (q : 0 < r) (e : r ≤ δ/4)
    (m : Room c k allowed z δ) (a : ¬ Good c k allowed z r) :
    ∃ x y, dist z x ≤ r ∧ dist z y ≤ r ∧ Leg c k allowed (δ/8) x y := by
  unfold Good at a
  push Not at a
  obtain ⟨x,w,n,h,l,v,t⟩ := a
  let u := critical k c
  let y := (quad c)^[n] x
  have i : u ≠ 0 := s.no_center k
  have g := norm_pos_iff.mpr i
  have U (b : ℂ) (j : b ∈ closedBall (u*z) (‖u‖*r)) : dist z (b/u) ≤ r := by
    rw [dist_comm,Plane.shifted i,div_le_iff₀ g,mul_comm r]
    exact mem_closedBall.mp j
  have W := U x w
  have V := U y v
  have L (j) (v : j < n) : 2*(2*(δ/8)) ≤ dist (critical j c/u) (y/u) := by
    have E := m.2.2 n l j v
    change δ ≤ dist (critical j c/u) z at E
    linarith only [E,V,e,p,dist_triangle_right (critical j c/u) z (y/u)]
  obtain ⟨G,H,b⟩ := lift (by positivity : 0 < ‖u‖*(2*(δ/8))) h
    (rfl : (quad c)^[n] x = y) (fun j v ↦ by
      have r₀ := L j v
      rw [scale_dist,le_div_iff₀ g] at r₀
      linarith only [r₀,mul_pos g p])
  refine ⟨x/u,y/u,W,V,n,h,l,?_⟩
  change ‖deriv ((quad c)^[n]) (u*(x/u))‖ < 10^20 ∧ ∃ f, Lift c f (u*(y/u)) n
    (‖u‖*(2*(δ/8))) ∧ f (u*(y/u)) = u*(x/u)
  rw [mul_div_cancel₀ _ i,mul_div_cancel₀ _ i]
  refine ⟨lt_of_not_ge fun g₀ ↦ ?_,G,H,b⟩
  exact t g₀ G (Lift_small H (mul_pos g q) (mul_le_mul_of_nonneg_left
    (by linarith only [e]) g.le)) b

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
