module

public import MandelbrotArea.RimReturnPlaneExchangeFloor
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
# Derivative-free motion test at an isolated collision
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

public lemma norm_gap (p : 0 < θ) (h : ∀ a : ℂ, x = a*y → θ < ‖a‖) :
    θ*‖y‖ ≤ ‖x‖ ∧ x ≠ 0 := by
  constructor
  · by_cases q : y = 0
    · rw [q,norm_zero,mul_zero]
      exact norm_nonneg _
    have U := h (x/y) (div_mul_cancel₀ _ q).symm
    rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr q)] at U
    exact U.le
  intro l
  have d := h 0 (by rw [l,zero_mul])
  rw [norm_zero] at d
  exact p.not_ge d.le

@[expose] public def scaleRate (c : ℂ) (i j : ℕ) := max ‖rate c i‖ ‖rate c j‖

variable {S₀ : ℝ → ℕ → Prop}

public theorem speed_via (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < σ) (m : 1 ≤ M)
    (q : Access c M S₀) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧
    ∀ {k i j : ℕ}, ‖critical k c‖ < r → Shielded c k B → S₀ r k →
      i < j → j ≤ k → Single c k i j σ →
      ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      dist (Moment.point c k i) (Moment.point c k j) ≤ θ →
      θ*scaleRate c i j ≤ ‖velocity c i - velocity c j‖ ∧ velocity c i ≠ velocity c j := by
  obtain ⟨A,g,F⟩ := FlightWindow.source b
  have G := one_pos.trans_le g
  obtain ⟨η,w,L⟩ := floors b t p
  obtain ⟨r,u,h,o,V⟩ := Exchange.collision_via s v b t p w m q
  let θ := min (σ/2) (min u (u/(2*A)))
  have f : θ ≤ σ/2 := min_le_left _ _
  have a : θ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have d : 2*θ*A ≤ u := by
    linarith only [(le_div_iff₀ (show 0 < 2*A by positivity)).mp
      (show θ ≤ u/(2*A) from (min_le_right _ _).trans (min_le_right _ _))]
  have y : 0 < θ := by unfold θ; positivity
  refine ⟨r,θ,h,y,?_⟩
  intro k i j z W P l J S x x₁ H
  have Ω := F s W (norm_nonneg _)
  obtain ⟨I₀,J₀⟩ := L s W l J S x x₁ (H.trans f)
  have Q := (Moment.close Ω (l.le.trans J) H (dist_self _ |>.le.trans y.le)).trans d
  obtain ⟨I,E⟩ := norm_gap o (V z W P l J l.le J₀ I₀ S x x₁ x Q)
  have Z := (norm_gap o (V z W P l J le_rfl J₀ J₀ S x x₁ x₁ Q)).1
  refine ⟨(mul_le_mul_of_nonneg_right a (le_trans (norm_nonneg _) (le_max_left _ _))).trans ?_,
    sub_ne_zero.mp E⟩
  rw [mul_max_of_nonneg _ _ o.le]
  exact max_le I Z

public theorem speed (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < σ) (m : 1 ≤ M)
    (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧
    ∀ {k i j : ℕ}, ‖critical k c‖ < r → Shielded c k B → Rings c k M Γ →
      i < j → j ≤ k → Single c k i j σ →
      ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      dist (Moment.point c k i) (Moment.point c k j) ≤ θ →
      θ*scaleRate c i j ≤ ‖velocity c i - velocity c j‖ ∧ velocity c i ≠ velocity c j := by
  exact speed_via s v b t p m (via_rings (M:=M) q).access

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
