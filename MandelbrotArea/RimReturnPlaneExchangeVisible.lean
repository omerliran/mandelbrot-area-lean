module

public import MandelbrotArea.RimReturnPlaneExchangeFrontier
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
# A nonzero observation forces a frontier on every nearby radius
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
public theorem regular_limit (L : Ultrafilter ι)
    (a : Holomorphic (L:Filter ι) Y D) (o : IsOpen D) (s : D ⊆ regularSet (L:Filter ι) Y) :
    ∃ H, AnalyticOnNhd ℂ H D ∧ ∀ z ∈ D, Regular (L:Filter ι) Y H z := by
  have m (z : ℂ) : ∃ v, z ∈ D → Tendsto (fun i ↦ Y i z) (L:Filter ι) (𝓝 v) := by
    by_cases e : z ∈ D
    · obtain ⟨y,j⟩ := point_limit L (s e)
      exact ⟨y,fun _ ↦ j⟩
    exact ⟨0,fun j ↦ (e j).elim⟩
  choose H q using m
  have w (z : ℂ) (u : z ∈ D) : AnalyticAt ℂ H z ∧ Regular (L:Filter ι) Y H z := by
    obtain ⟨r,p,A⟩ := a z u
    let E := ball z r ∩ D
    have b : IsOpen E := isOpen_ball.inter o
    have l : z ∈ E := ⟨mem_ball_self p,u⟩
    have j : ∀ᶠ i in (L:Filter ι), AnalyticOnNhd ℂ (Y i) E :=
      A.mono fun _ t ↦ t.mono (inter_subset_left.trans ball_subset_closedBall)
    have v := uniform j b (inter_subset_right.trans s) (fun x m ↦ q x m.2)
    have e := (v.differentiableOn (j.mono (fun _ h ↦ h.differentiableOn)) b).analyticOnNhd b
    exact ⟨e _ l,regular v e b l⟩
  exact ⟨H,fun z u ↦ (w z u).1,fun z u ↦ (w z u).2⟩

public lemma on_windows
    (a : ∀ᶠ i in l, AnalyticOnNhd ℂ (Y i) (Punctured.window c (κ₀ i) (ν₀ i) (r₁ i)))
    (t : Tendsto r₁ l atTop) : Holomorphic l Y (domain l c κ₀ ν₀) := by
  intro z u
  obtain ⟨r,d,p,b,A⟩ := eventually_inside u
  refine ⟨d/2,half_pos b,?_⟩
  filter_upwards [a,A,t.eventually (eventually_ge_atTop r)] with i h v w
  exact h.mono (((closedBall_subset_ball (half_lt_self b)).trans v).trans
    (larger (one_pos.trans_le p) w))

/-- A visible normalized value, bounded on some open seed but with
vanishing transfer cost, forces an entire interval of frontier distances. -/
public theorem visible (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ {κ₀ : ι → ℕ} {Z₀ : ι → ℂ → ℂ} {V₁ : ι → ℂ} {M : ℝ},
      (∀ i, ‖critical (κ₀ i) c‖ < r) → Tested c κ₀ (L:Filter ι) Z₀ B →
      let D := domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i + 1)
      let Y := forms c κ₀ Z₀
      Holomorphic (L:Filter ι) Y D →
      0 < M → (∀ i, V₁ i ∈ Punctured.window c (κ₀ i) (κ₀ i+1) M) →
      (∀ i, 1 ≤ ‖Y i (V₁ i)‖) → (D ∩ regularSet (L:Filter ι) Y).Nonempty →
      ∃ x ∈ D, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ D ∧
        ∀ t : ℝ, 0 < t → t < r → ∃ z ∈ sphere x t, z ∈ closure (regularSet (L:Filter ι) Y) ∧
          z ∉ regularSet (L:Filter ι) Y := by
  obtain ⟨r,p,q⟩ := Punctured.Branch.zero L s h b
  refine ⟨r,p,?_⟩
  intro κ₀ Z₀ V₁ M e T D Y A u f y m
  have n := Punctured.Branch.all_posts L s b T.shield
  have k := n.isConnected_compl_of_one_lt_rank (by simp)
  rw [compl_compl] at k
  apply interval A domain_open k.2 m
  intro v
  obtain ⟨H,a,d⟩ := regular_limit L A domain_open v
  have W : EqOn H 0 D := by
    apply q e T a
    rintro x ⟨δ,g,i⟩ l
    apply d
    refine ⟨_,lt_min g l,?_⟩
    filter_upwards [i] with j j₁
    exact ⟨min_le_right _ _, fun _ p ↦ (min_le_left _ _).trans (j₁ _ (Nat.le_of_lt_succ p))⟩
  obtain ⟨z,t₀⟩ := Univalent.cluster L V₁ (fun x ↦ (f x).1)
  have N : z ∈ D := window_limit (ν₀:=fun i ↦ κ₀ i+1) u t₀ f
  have P : 1 ≤ ‖H z‖ := ge_of_tendsto ((d z N).comp tendsto_id t₀).norm
    (Eventually.of_forall y)
  exact (zero_lt_one : (0:ℝ) < 1).not_ge (by simpa [show H z = 0 from W N] using P)

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
