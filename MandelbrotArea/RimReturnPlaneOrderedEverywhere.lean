module

public import MandelbrotArea.RimReturnPlaneOrderedNoFast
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
# Scarcity at every point of the connected obstruction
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo

public theorem scarcity_all (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ residual (L:Filter ι) c κ₀)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0)) :
    dilute (L:Filter ι) c κ₀ o := by
  intro ε p α a
  obtain ⟨R,V,A,F⟩ := no_fast L s b t e h g q p
  obtain ⟨d,u,w₀,Y⟩ := F α a
  refine ⟨d,u,by linarith only [V,A,w₀],?_⟩
  intro M
  filter_upwards [Y M] with i w U z n f
  apply count_between
  intro m m₀ q q₀ v
  obtain ⟨_,k⟩ := Finset.mem_filter.mp m₀
  obtain ⟨q₁,Q⟩ := Finset.mem_filter.mp q₀
  have t := Finset.mem_range.mp q₁
  have X : Avoid c U ((quad c)^[m] z) (q-m) α := by
    intro j h
    rw [← iterate_add_apply]
    exact f _ (by omega)
  have C := w _ _ _ (show 0 < q-m by omega)
    (by rw [← iterate_add_apply,Nat.sub_add_cancel v.le]) k Q X
  apply le_trans C.le
  refine Finset.card_le_card_of_injOn (fun j ↦ j+m) ?_ (fun _ _ _ _ z ↦ Nat.add_right_cancel z)
  intro j g
  change j+m ∈ Finset.filter (fun a ↦ m < a ∧ a < q) (hits c U o z ε n)
  obtain ⟨b₀,f₀,E⟩ := Finset.mem_filter.mp g
  have l := Finset.mem_range.mp b₀
  rw [← iterate_add_apply] at E
  have S : 1024*(‖U‖*R) + ‖U‖*d ≤ ‖U‖*ε := by
    have H := mul_le_mul_of_nonneg_left
      (show 1024*R+d ≤ ε by linarith only [A,w₀]) (norm_nonneg U)
    linarith only [H]
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,
    by omega,by omega⟩
  apply mem_closedBall.mpr
  linarith only [S,mem_ball.mp E,mem_closedBall.mp Q,
    dist_triangle ((quad c)^[j+m] z) ((quad c)^[q] z) (U*o)]

/-- Every point of a single nontrivial continuum has the two
restrictions simultaneously, without a countable exceptional set. -/
public theorem everywhere (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i)) :
    ∃ S ⊆ residual (L:Filter ι) c κ₀, IsCompact S ∧ IsConnected S ∧ S.Nontrivial ∧
      ∀ o ∈ S, repeated (L:Filter ι) c κ₀ o ∧ dilute (L:Filter ι) c κ₀ o := by
  have q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w ε e)] with i H
    simpa only [dist_zero_right,norm_norm] using H.1
  obtain ⟨S,j,k,f,n⟩ := residual_continuum L s h b t p w
  obtain ⟨θ,_,_,y,_,_,a⟩ := trial_focus L s b t p w
  have V : 1 ≤ T+1 := by linarith
  exact ⟨S,j,k,f,n,fun o u ↦ ⟨forced_visits L s b V y a.fine
    ⟨(j u).1, fun l ↦ (j u).2 (Or.inl l)⟩,scarcity_all L s b V y a.fine (j u) q⟩⟩

/-- One point with positive relative frequency now suffices. -/
public theorem one_point (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      Trial c B T R N ε (κ₀ i))
    (h : ∀ S ⊆ Reach.clear (L:Filter ι) c κ₀, IsCompact S → IsConnected S →
      S.Nontrivial → (∀ o ∈ S, repeated (L:Filter ι) c κ₀ o) →
      ∃ o ∈ S, concentrated (L:Filter ι) c κ₀ o) : Ample c := by
  by_contra u
  obtain ⟨S,g,k,f,n,D⟩ := everywhere L s u b t p w
  obtain ⟨o,j,a⟩ := h S (g.trans sdiff_subset) k f n (fun x m ↦ (D x m).1)
  exact a.excludes (D o j).2

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
