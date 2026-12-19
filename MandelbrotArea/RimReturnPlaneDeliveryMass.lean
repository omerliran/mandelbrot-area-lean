module

public import MandelbrotArea.RimReturnPlaneDeliveryAvoid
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
# Transporting a uniform bound from a target to a source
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- The mass of the source costs at most one copy of the transfer error,
independently of the upper bound on the hitting time. -/
public theorem mass (e : ‖c‖ ≤ 2) (B₀ : Budget c 0 F X)
    (p : 0 < R) (m : 48*R < d) (q : S ⊆ ball (0:ℂ) T)
    (a : 0 < ‖u‖) (v : 48*R*T ≤ d*ε) (b : 0 < T)
    (h : ∀ z ∈ closedBall o (2*R), ∃ i ≤ k, (quad c)^[i] z ∈ physical u S)
    (f : Fast c (physical u S) o R d)
    (l : MeasurableSet (physical u (cthickening ε S)))
    (j : physical u (cthickening ε S) ⊆ ball (0:ℂ) 4)
    (i : closedBall o R ⊆ ball (0:ℂ) 4) :
    (∫ z in closedBall o R, ‖F z‖) ≤
      (∫ z in physical u (cthickening ε S), ‖F z‖) + X := by
  have H := Exterior.Sweep.sweep e B₀ (measurableSet_closedBall.union l)
    (union_subset i j) measurableSet_closedBall subset_union_left
  have V : Exterior.Sweep.source c (closedBall o R ∪ physical u (cthickening ε S))
      (closedBall o R) ⊆ physical u (cthickening ε S) := by
    intro z M
    by_contra N
    obtain ⟨n,t,y,w⟩ := Exterior.Sweep.first M
    apply no_loop p m q a v b h f (M.1.resolve_right N) t y
    intro r J K
    rcases r.eq_zero_or_pos with A|A
    · subst r
      exact N K
    exact w r A J (Or.inr K)
  have Z := Exterior.Sweep.mono B₀.integrable V
  rw [exact_mass (V.trans j),exact_mass j] at Z
  exact H.trans (add_le_add_left Z _)

/-- A scale-invariant bound inside the source disk. -/
public lemma point_bound (s : 0 < ‖u‖) (p : 0 < r)
    (a : AnalyticOnNhd ℂ (zoom u F) (closedBall o r))
    (i : IntegrableOn F (closedBall (u*o) (‖u‖*r)))
    (v : (∫ z in closedBall (u*o) (‖u‖*r), ‖F z‖) ≤ C)
    (m : z ∈ ball o (r/2)) : ‖zoom u F z‖ ≤ C/(r/8)^2 := by
  have j : closedBall (u*z) (4*(‖u‖*(r/8))) ⊆ closedBall (u*o) (‖u‖*r) := by
    apply closedBall_subset_closedBall'
    rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
    linarith only [mul_le_mul_of_nonneg_left (mem_ball.mp m).le s.le]
  have H := (Exterior.submean (by positivity) j (unzoom (norm_pos_iff.mp s) a) i).trans v
  rw [zoom,norm_mul,norm_pow,le_div_iff₀ (by positivity)]
  rw [mul_pow] at H
  linarith only [H]

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
