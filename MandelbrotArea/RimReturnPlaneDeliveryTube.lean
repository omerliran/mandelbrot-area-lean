module

public import MandelbrotArea.RimReturnPlaneDeliveryRoute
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
# Return to a punctured target from the whole limiting family of images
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

/-- Every prefix image of the same disk about the critical value is
allowed. The index of the intermediate image can change with resolution. -/
@[expose] public def tube (c : ℂ) (k j : ℕ) (α : ℝ) : Set ℂ :=
  {x | ∃ i ≤ j, ∃ z ∈ ball c (α*‖critical k c‖^2), (quad c)^[i] z/critical k c = x}

@[expose] public def limitTube (l : Filter ι) (c : ℂ) (κ₀ ν₀ : ι → ℕ) (α : ℝ) : Set ℂ :=
  {y | ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ z ∈ tube c (κ₀ i) (ν₀ i) α, dist z y ≤ ε}

public lemma transport (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (p : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ {ι : Type} {l : Filter ι} {κ₀ ν₀ : ι → ℕ} {x : ℂ},
      (∀ᶠ i in l, Shielded c (κ₀ i) B ∧ ν₀ i ≤ κ₀ i ∧ η ≤ ‖dyn c (ν₀ i+1)‖ ∧
        ‖Moment.point c (κ₀ i) (ν₀ i)‖ ≤ T) →
      Tendsto (fun i ↦ Moment.point c (κ₀ i) (ν₀ i)) l (𝓝 x) →
      limitTube l c κ₀ ν₀ α ∩ Reach.clear l c κ₀ ⊆
        reaches l c κ₀ (closedBall x R \ {x}) := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  obtain ⟨v,q,g,j⟩ := Reach.narrow (half_pos p) t
  let ν := v/32
  have h : 0 < ν := by unfold ν;positivity
  have l₀ : 512*ν ≤ 1 := by unfold ν;linarith only [g]
  have U := one_pos.trans_le a
  have W := one_pos.trans_le t
  refine ⟨ν/A,by positivity,?_⟩
  rintro ι l κ₀ ν₀ x w V y ⟨J,ρ,o,Z⟩
  let M := ‖y‖+1
  have y₀ : 1 ≤ M := le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨μ,m,L,H⟩ := Reach.narrow (half_pos o) (by linarith only [y₀] : 1 ≤ 2*M)
  let K := μ*η/(16*T*A)
  have K₀ : 0 < K := by unfold K; positivity
  have D : 0 < ρ/8 := by positivity
  apply shifted_reach s (half_pos K₀) D
  filter_upwards [w,Z,J _ (lt_min one_pos D),Metric.tendsto_nhds.mp V
    _ (lt_min (half_pos K₀) (half_pos p))] with n w₁ z₀ j₀ V₀ z r
  obtain ⟨w₂,w₃,w₄,w₅⟩ := w₁
  obtain ⟨_,⟨i,l₁,f,y₁,rfl⟩,i₀⟩ := j₀
  let k := κ₀ n
  let B₀ := (quad c)^[i] f/critical k c
  let X := Moment.point c k i
  have Q : ρ ≤ dist X y := z₀.2 i (Nat.lt_succ_of_le (l₁.trans w₃))
  have E : dist z y ≤ ρ/8 := mem_closedBall.mp r
  obtain ⟨B₁,B₂⟩ := le_min_iff.mp (show dist B₀ y ≤ min 1 (ρ/8) from i₀)
  have I : dist z B₀ ≤ dist B₀ X := by
    linarith only [B₂,Q,E,o,dist_triangle_right z B₀ y,dist_triangle X B₀ y,dist_comm B₀ X]
  have Y : 8*μ*(2*M) < dist z X := by
    linarith only [Q,E,H,o,dist_triangle X z y,dist_comm z X]
  rw [div_mul_eq_mul_div,mul_div_assoc] at y₁
  obtain ⟨B₃,B₄⟩ := route (F s w₂ (norm_nonneg _)) l₁ w₃ h l₀ y₁ t w₅ w₄ I (Reach.nearby B₁) m L Y
  obtain ⟨v₀,v₁⟩ := lt_min_iff.mp V₀
  let X₁ := (quad c)^[ν₀ n-i] (critical k c*z)/critical k c
  let X₂ := Moment.point c k (ν₀ n)
  change K < dist X₁ X₂ at B₃
  change dist X₁ X₂ ≤ 8*(32*ν)*T at B₄
  change dist X₂ x < _ at v₀ v₁
  refine ⟨ν₀ n-i,(Nat.sub_le _ _).trans w₃,?_,?_⟩
  · linarith only [B₃,v₀,dist_triangle_right X₁ X₂ x]
  unfold ν at B₄
  linarith only [B₄,j,v₁,dist_triangle X₁ X₂ x]

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
