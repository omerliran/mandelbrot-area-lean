module

public import MandelbrotArea.RimReturnPlaneMotionBroad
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
# Exterior range on the full parameter disk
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- The phase derivative cannot contract by a fixed factor at
any moving parameter in a compact subdisk. -/
public theorem no_contraction_inside (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < α) (q : α < 1) (u : 0 < δ) (v : δ < 1) :
    ∀ᶠ i in (L:Filter ι), ∀ z ∈ ball (0:ℂ) α,
      1-δ < ‖lagSlope c (κ₀ i) (I₀ i) (J₁ i) z‖ := by
  obtain ⟨r,M,o,a,H⟩ := full_family L s f b₀ t e w p q
  obtain ⟨ρ,b,ρ₀,b₁,F⟩ := trap_radius o a u v
  obtain ⟨m,_,Y⟩ := deep_zeros L s f b₀ t e w p q ρ₀
  filter_upwards [H,Y,disk_flat L s f b₀ t e w b₁ q,w _ one_pos] with i G U X g z h
  obtain ⟨Z,J⟩ := U
  let x := atScale c (κ₀ i) z
  have R := proximity_pos s.exceptional_mem.2 (κ₀ i)
  have W : x ∈ ball c (α*proximity c (κ₀ i)) := by
    unfold x
    rw [mem_ball,scale_distance s,mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp h) R
  have E := gap_clear c (κ₀ i) x (ball_subset_ball (mul_le_of_le_one_left R.le q.le) W)
    _ (Nat.lt_succ_of_le (g.2.first.le.trans g.2.last))
  have A : AnalyticOnNhd ℂ (relativeMap x (I₀ i) (J₁ i)) (ball 1 r) := by
    intro y _
    have T₀ : AnalyticAt ℂ (fun b ↦ critical (I₀ i) x*b) y :=
      analyticAt_const.fun_mul analyticAt_id
    exact ((iterate_entire x (J₁ i-I₀ i) _ (mem_univ _)).comp T₀).div analyticAt_const E
  obtain ⟨B₁,B₂⟩ := J _ (ball_subset_closedBall W)
  change 1-δ < ‖deriv ((quad x)^[J₁ i-I₀ i]) (critical (I₀ i) x)‖
  rw [← relative_center E]
  apply F (n:=m) A (G _ W) (X _ W)
  exact ⟨_,mem_closedBall.mpr B₂,by rw [relative_iterate E,B₁,zero_div]⟩

/-- The limiting phase derivative takes its values in the closed
exterior of the unit disk on the full open parameter disk. -/
public theorem exterior_slope (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun v ↦ lagSlope c (κ₀ v) (I₀ v) (J₁ v)) G
        (L:Filter ι) (ball 0 1) ∧ ∀ z ∈ ball (0:ℂ) 1, 1 ≤ ‖G z‖ := by
  obtain ⟨G,g,H,_⟩ := slope_limit L s f b₀ t e w
  refine ⟨G,g,H,?_⟩
  intro z u
  obtain ⟨α,p,q⟩ := exists_between (mem_ball_zero_iff.mp u)
  by_contra! N
  let δ := (1-‖G z‖)/2
  have P : 0 < δ := half_pos (sub_pos.mpr N)
  have X : δ < 1 := by unfold δ; linarith only [norm_nonneg (G z)]
  have D := no_contraction_inside L s f b₀ t e w ((norm_nonneg _).trans_lt p) q P X
  have A := ge_of_tendsto (H.tendsto_at u).norm
    (D.mono fun _ b ↦ (b z (mem_ball_zero_iff.mpr p)).le)
  unfold δ at A
  linarith only [A,N]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
