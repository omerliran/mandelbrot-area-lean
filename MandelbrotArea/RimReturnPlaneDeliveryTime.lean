module

public import MandelbrotArea.RimReturnPlaneDeliveryLong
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
# Keeping the margin and recovering the final derivative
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

open Duo
variable {u₀ : ℕ} {σ₀ : ι → ℕ}

public theorem timed (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    ∃ θ : ℝ, ∃ x : ℂ, 0 < θ ∧ x ≠ 0 ∧ Isolated (Reach.clear (L:Filter ι) c κ₀) x ∧
      Focused (L:Filter ι) c κ₀ B (T+1) θ (fun k i ↦ k+1 ≤ (u₀+1)*(k+1-i)) x := by
  obtain ⟨d,θ,p,v,F⟩ := Revisit.select b t e u₀
  have a : 1 ≤ T+1 := by linarith
  obtain ⟨r,γ,N,y,_,H⟩ := local_count b a v (2*u₀+1)
  let Q := fun k i : ℕ ↦ k+1 ≤ (u₀+1)*(k+1-i)
  have U (ε : ℝ) (l : 0 < ε) : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧
      ∃ j k, Revisit c (κ₀ i) j k (T+1) θ ε ∧ Q (κ₀ i) j := by
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w _ (lt_min p l))] with j f
    obtain ⟨i,k,g,u⟩ := F s f (min_le_left _ _)
    exact ⟨f.2.1,i,k,g.relax (min_le_right _ _),u⟩
  obtain ⟨x,_,J⟩ := Duo.focus L U
  have X := J.nonzero s b
  have G : Focused (L:Filter ι) c κ₀ B (T+1) θ
      (fun k i ↦ (visits c k k (Moment.point c k i) r).card ≤ N) x := by
    intro ε l
    filter_upwards [J ε l] with j f
    obtain ⟨h,i,k,g,u,m⟩ := f
    exact ⟨h,i,k,g,(H s h le_rfl (interior_time (g.first.trans_le g.last) u)
      g.strong g.bounded).1,m⟩
  obtain ⟨ρ,q,P⟩ := Duo.isolated L X (half_pos y) (Duo.local_bound y G)
  exact ⟨θ,x,v,X,⟨J.missing,ρ,q,fun z m n ↦ P z (dist_pos.mpr n) (mem_closedBall.mp m)⟩,J⟩

public lemma destination (s : InfiniteReturns c) (b : 1 ≤ B)
    (i : Isolated (Reach.clear l c κ₀) x)
    (m : Tendsto (fun v ↦ Moment.point c (κ₀ v) (ν₀ v)) l (𝓝 x))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (ν₀ v) (σ₀ v) T η ε) :
    Tendsto (fun v ↦ Moment.point c (κ₀ v) (σ₀ v)) l (𝓝 x) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ v in l, Shielded c (κ₀ v) B ∧ σ₀ v ≤ κ₀ v ∧
      δ ≤ ‖dyn c (σ₀ v+1)‖ ∧ ‖Moment.point c (κ₀ v) (σ₀ v)‖ ≤ T := by
  have q : Tendsto (fun v ↦ Moment.point c (κ₀ v) (σ₀ v)) l (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [Metric.tendsto_nhds.mp m _ (half_pos e),h _ (half_pos e)] with v u j
    exact (dist_triangle _ (Moment.point c (κ₀ v) (ν₀ v)) _).trans_lt (by linarith only [u,j.2.gap])
  obtain ⟨r,d,_,p,y,V⟩ := isolated_count s b i
  refine ⟨q,d,y,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp q _ p,h 1 one_pos,V] with v l j g
  exact ⟨j.1,j.2.last,(g j.1).2 _ (mem_visits.mpr ⟨j.2.last,l.le⟩),j.2.next⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
