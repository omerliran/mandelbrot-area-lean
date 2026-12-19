module

public import MandelbrotArea.RimReturnPlanePolarPrefix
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
# A uniform velocity gap for isolated collisions along the filter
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

public theorem Law.collision (h₀ : Law l c κ₀ B) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < σ) (w : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ m in l, let k := κ₀ m; ∀ ⦃i j n : ℕ⦄,
      i < j → j ≤ k → n ≤ j → η ≤ ‖dyn c (j+1)‖ → η ≤ ‖dyn c (n+1)‖ →
      Single c k i j σ → ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      ‖Moment.point c k n‖ ≤ T → Moment.fraction c i j ≤ θ →
      ∀ a : ℂ, velocity c i - velocity c j = a*rate c n → θ < ‖a‖ := by
  obtain ⟨M₀,m₀,H⟩ := Moment.circle b t p
  obtain ⟨A,g,F⟩ := FlightWindow.source b
  obtain ⟨R₀,r₀,H₀⟩ := h₀.bound M₀ m₀
  have e := m₀
  have G := one_pos.trans_le g
  have U := one_pos.trans_le t
  have D := price_pos g t e w
  obtain ⟨C,h,V⟩ := prefix_bound (c:=c) (B:=B) A t w e r₀
  let Z := σ*(C/(η/(8*A*T^3))+price A T M₀ η)
  let X := 1/(4*Z)
  have a₀ : 0 < Z := by unfold Z; positivity
  have X₀ : 0 < X := by unfold X; positivity
  let θ := min (1/2) (min (X^2) X)
  have f : θ ≤ 1/2 := min_le_left _ _
  have d : θ ≤ X^2 := (min_le_right _ _).trans (min_le_left _ _)
  have j₀ : θ ≤ X := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,by unfold θ; positivity,?_⟩
  filter_upwards [h₀.shield,H₀] with m W P
  dsimp only
  intro i j n L Y N S R I x x₁ x₂ J u E
  have Ω := F s W (norm_nonneg _)
  obtain ⟨β,g₀⟩ := QuadTransfer.construct (s.nonzero (n+1))
  obtain ⟨d₀,b₀,b₁,c₀⟩ := H s W I.1 x
  have Q := V Ω P (L.le.trans Y) Y (N.trans Y) g₀ x₂ R (J.trans f) E
  have K := detect Ω g₀ L Y N x₁ x w S I b₀ b₁ t e
    c₀ Q
  have B₀ := charge_lower Ω (L.le.trans Y) S t x x₁
  have A₀ := separation h p (by positivity) D B₀ (by positivity) (by positivity) b₁ K
  by_contra! O
  have R₀ : Real.sqrt (Moment.fraction c i j) ≤ X :=
    (Real.sqrt_le_iff).mpr ⟨X₀.le,J.trans d⟩
  have Q₀ : 1 ≤ Z*(X+X) := A₀.trans
    (mul_le_mul_of_nonneg_left (add_le_add R₀ (O.trans j₀)) a₀.le)
  have T₀ : Z*(X+X) = 1/2 := by unfold X;field_simp;ring
  linarith only [Q₀,T₀]

public theorem Law.speed (q : Law l c κ₀ B) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < σ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ m in l, let k := κ₀ m; ∀ ⦃i j : ℕ⦄,
      i < j → j ≤ k → Single c k i j σ →
      ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      dist (Moment.point c k i) (Moment.point c k j) ≤ θ →
      θ*scaleRate c i j ≤ ‖velocity c i - velocity c j‖ ∧ velocity c i ≠ velocity c j := by
  obtain ⟨A,g,F⟩ := FlightWindow.source b
  have G := one_pos.trans_le g
  obtain ⟨η,w,L⟩ := floors b t p
  obtain ⟨u,o,V₀⟩ := q.collision s b t p w
  let θ := min (σ/2) (min u (u/(2*A)))
  have f : θ ≤ σ/2 := min_le_left _ _
  have a : θ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have d : 2*θ*A ≤ u := by
    linarith only [(le_div_iff₀ (show 0 < 2*A by positivity)).mp
      (show θ ≤ u/(2*A) from (min_le_right _ _).trans (min_le_right _ _))]
  have y : 0 < θ := by unfold θ; positivity
  refine ⟨θ,y,?_⟩
  filter_upwards [q.shield,V₀] with m W V
  dsimp only
  intro i j l J S x x₁ H
  have Ω := F s W (norm_nonneg _)
  obtain ⟨I₀,J₀⟩ := L s W l J S x x₁ (H.trans f)
  have Q := (Moment.close Ω (l.le.trans J) H (dist_self _ |>.le.trans y.le)).trans d
  obtain ⟨I,E⟩ := norm_gap o (V l J l.le J₀ I₀ S x x₁ x Q)
  have Z := (norm_gap o (V l J le_rfl J₀ J₀ S x x₁ x₁ Q)).1
  refine ⟨(mul_le_mul_of_nonneg_right a (le_trans (norm_nonneg _) (le_max_left _ _))).trans ?_,
    sub_ne_zero.mp E⟩
  rw [mul_max_of_nonneg _ _ o.le]
  exact max_le I Z

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
