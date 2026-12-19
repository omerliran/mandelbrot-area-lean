module

public import MandelbrotArea.RimReturnPlaneDeliveryTube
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
# A single regular set invariant under every short landing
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


public structure Flow (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (S W : Set ℂ) : Prop
    extends Polar.Protected l c κ₀ S W where
  back : reaches l c κ₀ W ∩ Reach.clear l c κ₀ ⊆ W

public theorem necessary_data (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i))
    (k : IsCompact S) (u : S ⊆ Reach.clear (L:Filter ι) c κ₀) :
    ∃ (k : ι → ℕ) (Z : ι → ℂ → ℂ), k =ᶠ[(L:Filter ι)] κ₀ ∧
      Tested c k (L:Filter ι) Z B ∧
      Tendsto (fun i ↦ ‖critical (k i) c‖) (L:Filter ι) (𝓝 0) ∧
      Holomorphic (L:Filter ι) (forms c k Z) (Reach.clear (L:Filter ι) c k) ∧
      Flow (L:Filter ι) c κ₀ S (regularSet (L:Filter ι) (forms c k Z)) := by
  have v := (Ultrafilter.frequently_iff_eventually.mp (w 1 one_pos)).mono fun _ i ↦ i.2.1
  have q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w ε e)] with i H
    simpa only [dist_zero_right,norm_norm] using H.1
  obtain ⟨P,r,V⟩ := compact_window k u
  by_contra n
  apply Polar.Law.incompatible L _ s b t p w
  refine ⟨v,?_⟩
  intro M m
  let A := max P M
  have W : ∃ R : ℝ, 2*A ≤ R ∧ ∀ᶠ i in (L:Filter ι), Polar.Bound c (κ₀ i) A R := by
    by_contra j
    obtain ⟨k,Z,y,X,D,F⟩ := Polar.obstruction_data L s h b v q (r.trans (le_max_left P M))
      (V.mono fun _ a ↦ a.trans (larger (one_pos.trans_le r) (le_max_left _ _))) j
    have q' : Tendsto (fun i ↦ ‖critical (k i) c‖) (L:Filter ι) (𝓝 0) :=
      q.congr' (y.symm.mono fun _ e ↦ by rw [e])
    obtain ⟨a,_,d⟩ := partial_limit (c:=c)
      (W:=regularSet (L:Filter ι) (forms c k Z)) y.symm
    exact n ⟨k,Z,y,X,q',D,F,(inter_subset_inter d a).trans (pull L s X q' D)⟩
  obtain ⟨r₀,d,j⟩ := W
  have a : M ≤ A := le_max_right _ _
  refine ⟨r₀,by linarith only [a,d],?_⟩
  filter_upwards [j] with i e
  intro F X z t y H f l
  exact e t y H f (larger (one_pos.trans_le m) a l)

public theorem necessary (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i))
    (k : IsCompact S) (u : S ⊆ Reach.clear (L:Filter ι) c κ₀) :
    ∃ W, Flow (L:Filter ι) c κ₀ S W := by
  obtain ⟨_,_,_,_,_,_,f⟩ := necessary_data L s h b t p w k u
  exact ⟨_,f⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
