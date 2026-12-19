module

public import MandelbrotArea.RimReturnPlaneSurvivorGate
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
# One compact annulus suffices for every resolution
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo Delivery
variable {σ₀ : ι → ℕ}

public theorem gate_exists (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (p : 0 < ρ) (q : 0 < α)
    (m : Tendsto (fun v ↦ Moment.point c (κ₀ v) (ν₀ v)) l (𝓝 x))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (ν₀ v) (σ₀ v) T η ε) :
    ∃ β d : ℝ, 0 < β ∧ β ≤ α ∧ 0 < d ∧
      ∀ᶠ v in l, gate c (κ₀ v) (σ₀ v) β (closedBall x ρ \ ball x d) := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  have U := one_pos.trans_le t
  have V := one_pos.trans_le a
  obtain ⟨u,Q,m₀,k₀⟩ := Reach.narrow (by positivity : 0 < ρ/2) t
  let ν := min u (α*A)
  have y : 0 < ν := lt_min Q (by positivity)
  have w : 16*ν ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (by norm_num : (0:ℝ) ≤ 16)).trans m₀
  let d := min (ρ/4) ((ν*η/(16*T*A))/2)
  have z : 0 < d := by unfold d; positivity
  have g : 2*d ≤ ν*η/(16*T*A) :=
    by linarith only [show d ≤ (ν*η/(16*T*A))/2 from min_le_right _ _]
  have G : 8*ν*T+d+d ≤ ρ := by
    linarith only [k₀,mul_le_mul_of_nonneg_right (show ν ≤ u from min_le_left _ _) U.le,
      show d ≤ ρ/4 from min_le_left _ _]
  refine ⟨ν/A,d,by positivity,(div_le_iff₀ V).mpr (min_le_right _ _),z,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp m d z,h d z] with v i j
  exact Survivor.shield (F s j.1 (norm_nonneg _)) t j.2 y w i.le g G

public lemma limiting (h : β₁ ≤ α) :
    limitTube l c κ₀ σ₀ β₁ ⊆ limitTube l c κ₀ σ₀ α := by
  intro z m ε p
  filter_upwards [m ε p] with v H
  obtain ⟨y,⟨n,j,w,b,q⟩,t⟩ := H
  exact ⟨y,⟨n,j,w,ball_subset_ball (mul_le_mul_of_nonneg_right h (sq_nonneg _)) b,q⟩,t⟩

public theorem outside (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : z ∉ limitTube (L:Filter ι) c κ₀ σ₀ α) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ v in (L:Filter ι), ∀ y ∈
      closedBall (critical (κ₀ v) c*z) (‖critical (κ₀ v) c‖*r),
      y/critical (κ₀ v) c ∉ tube c (κ₀ v) (σ₀ v) α := by
  obtain ⟨r,p,g⟩ := not_forall.mp h |>.imp fun _ t ↦ not_imp.mp t
  refine ⟨r,p,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr g] with v m y d i
  apply m
  refine ⟨_,i,?_⟩
  rw [Plane.shifted (s.no_center _),div_le_iff₀ (norm_pos_iff.mpr (s.no_center _)),mul_comm r]
  exact mem_closedBall.mp d

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
