module

public import MandelbrotArea.RimReturnPlaneFlightUncovered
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
# Simultaneous propagation through separate regions for the coverage test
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

public theorem regions_access
    (d : IsOpen D) (o : (0 : ℂ) ∉ D)
    (u : IsClosed U) (g : IsTotallyDisconnected (uncovered S U D))
    (m : 1 ≤ M₀) (c : ℂ) :
    Access c 1 (Tracks c U D S M₀) := by
  refine ⟨fun e v ↦ v.relax e,?_⟩
  intro B M s h b _ n
  let J := max M M₀
  have t : M ≤ J := le_max_left _ _
  have r : M₀ ≤ J := le_max_right _ _
  have p := n.trans t
  have y := one_pos.trans_le p
  let L := Ultrafilter.of (atTop:Filter ℝ)
  obtain ⟨δ,a,K⟩ := visible L s h b
  by_contra! V
  let R := fun v : ℝ ↦ max v (2*J)
  have d₀ : Tendsto R (L:Filter ℝ) atTop :=
    (tendsto_atTop_mono (f:=id) (fun v ↦ le_max_left v (2*J)) tendsto_id).mono_left
      (Ultrafilter.of_le _)
  have l (v : ℝ) : 2*J ≤ R v := le_max_right _ _
  have i (v : ℝ) : 0 < R v := lt_of_lt_of_le (by positivity) (l v)
  choose k F X z e f j v b₁ A G H using fun v ↦ V (min δ (1/R v)) (R v)
    (lt_min a (one_div_pos.mpr (i v))) ((mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans (l v))
  choose Z P B₁ A₁ N strong W using fun v₀ ↦ normalize p (l v₀) (v v₀) (b₁ v₀) (A v₀)
    (larger (one_pos.trans_le n) t (G v₀)) (H v₀)
  have small : Tendsto (fun v ↦ ‖critical (k v) c‖) (L:Filter ℝ) (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ (e v).le.trans (min_le_right _ _))
      (tendsto_const_nhds.div_atTop d₀)
  have T : Tested c k (L:Filter ℝ) Z B :=
    ⟨f,fun v ↦ 1/R v,tendsto_const_nhds.div_atTop d₀,B₁⟩
  have a₀ : Holomorphic (L:Filter ℝ) (forms c k Z) (domain (L:Filter ℝ) c k (fun v ↦ k v+1)) :=
    on_windows (ν₀:=fun v ↦ k v+1) (Eventually.of_forall A₁) d₀
  have E (r : ℝ) (a : 0 < r) : ∀ᶠ v in (L:Filter ℝ), Tracks c U D S M₀ r (k v) := by
    have Z₁ : Tendsto (fun v ↦ 1/R v) (L:Filter ℝ) (𝓝 0) := tendsto_const_nhds.div_atTop d₀
    filter_upwards [Z₁.eventually (ge_mem_nhds a)] with v₁ u
    exact (j v₁).relax ((min_le_right _ _).trans u)
  have v₀ := near_subset (l:=(L:Filter ℝ)) (κ₀:=k) (c:=c) u
    (fun r l ↦ (E _ l).mono fun _ h ↦ h.1)
  have e₀ := initial_subset (l:=(L:Filter ℝ)) (κ₀:=k) (c:=c) d o
    (fun r l ↦ (E _ l).mono fun _ h ↦ h.2.1)
  have W₀ := Eventually.of_forall (f:=(L:Filter ℝ)) W
  have z₁ : S ⊆ regularSet (L:Filter ℝ) (forms c k Z) := by
    intro x x₀
    exact seed L p W₀ (Eventually.frequently (Eventually.of_forall fun v ↦
      ⟨x,larger (one_pos.trans_le m) r ((j v).2.2 x₀),by rw [dist_self]; positivity⟩))
  have sub := frontier_uncovered L s T small v₀ e₀ a₀ p W₀ z₁
  have starter := started (V₁:=z) L p W₀ (fun v ↦ larger (one_pos.trans_le n) t (G v))
  have Q := regular_extension a₀ (starter.mono inter_subset_right)
    (fun I j q ↦ g I (j.trans sub) q)
  obtain ⟨u₀,_,ρ,h₀,C,F₀⟩ := K (fun v ↦ (e v).trans_le (min_le_left _ _)) T a₀
    (by positivity : 0 < 2*J) N strong starter
  obtain ⟨z₀,l₀,_,n₀⟩ := F₀ _ (half_pos h₀) (half_lt_self h₀)
  exact n₀ (Q (C (closedBall_subset_closedBall (half_lt_self h₀).le
    (sphere_subset_closedBall l₀))))


public theorem regions_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R)
    (kₛ : IsCompact S) (s₀ : S ⊆ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1))
    (g : IsTotallyDisconnected (uncovered S (postLimit (L:Filter ι) c κ₀)
      (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1))))
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i)) : Ample c := by
  have o : (0:ℂ) ∉ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1) := by
    rintro ⟨r,l,i⟩
    exact l.not_ge (by simpa using i.exists.choose_spec.1)
  obtain ⟨M,a,V⟩ := compact_window kₛ s₀
  apply trial_coverage s b t p (regions_access domain_open o post_closed g a c) (N:=N)
  intro ε e
  obtain ⟨i,i₀,q,u,v⟩ := ((w _ e).and_eventually ((near_eventually L c κ₀ e).and
    ((initial_eventually (L:Filter ι) c κ₀ e).and V))).exists
  exact ⟨κ₀ i,⟨q,u,v⟩,i₀⟩

public theorem interior_regions {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (kₛ : IsCompact S) (s₀ : S ⊆ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1))
    (g : IsTotallyDisconnected (uncovered S (postLimit (L:Filter ι) c κ₀)
      (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1))))
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i)) : Ample c := by
  obtain ⟨d,J,y,F⟩ := InteriorTrial.reduce u s b t e p
  exact regions_coverage (N:=J) L s b t y kₛ s₀ g fun ε z ↦ (w _ z).mono (fun _ ↦ F)


end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
