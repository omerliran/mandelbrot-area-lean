module

public import MandelbrotArea.RimReturnPlaneOrderedAnchors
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
# Large intervening counts on every close return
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

/-- At all but countably many residual points, sufficiently close
returns must make unboundedly many visits at any prescribed outer scale
before they can close. The clearance determines only the inner radius. -/
public theorem no_early (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ residual (L:Filter ι) c κ₀) (l : o ∉ exceptions (L:Filter ι) c κ₀)
    (u₀ : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ 1025*R ≤ ε ∧ ∀ α : ℝ, 0 < α → ∃ d : ℝ, 0 < d ∧ d ≤ R ∧ ∀ N : ℕ,
      ∀ᶠ i in (L:Filter ι), let u := critical (κ₀ i) c
        ∀ z y : ℂ, ∀ n : ℕ, 0 < n → (quad c)^[n] z = y →
          z ∈ closedBall (u*o) (‖u‖*d) → y ∈ closedBall (u*o) (‖u‖*d) →
          Avoid c u z n α → N < (prior c y z n (‖u‖*R)).card := by
  obtain ⟨R,r,p,W,j₁,K⟩ := return_cap L s b t e h ⟨g.1,fun a ↦ g.2 (Or.inl a)⟩ u₀
  have v := p.trans_le W
  refine ⟨R,v,j₁,?_⟩
  intro α a
  obtain ⟨d,x,X⟩ := g.1
  obtain ⟨m,P⟩ := (resolution_lim.eventually (gt_mem_nhds (lt_min (lt_min a v) x))).exists
  obtain ⟨⟨M,Z⟩,D⟩ := lt_min_iff.mp P |>.imp_left lt_min_iff.mp
  have L₀ : o ∉ anchors (L:Filter ι) c κ₀ (resolution m) (resolution m) :=
    fun t ↦ l (mem_iUnion.mpr ⟨m,t⟩)
  have F := mt (fun J ↦ (show o ∈ anchors (L:Filter ι) c κ₀ (resolution m) (resolution m) from
    ⟨fun h ↦ g.2 (Or.inr h),D.le.trans X.exists.choose_spec.1,J⟩)) L₀
  obtain ⟨ρ,u,Q⟩ := not_forall.mp F |>.imp fun _ j ↦ not_imp.mp j
  refine ⟨min ρ r,lt_min u p,(min_le_right ..).trans W,?_⟩
  intro N
  filter_upwards [K α a N,Ultrafilter.eventually_not.mpr Q] with i k f U z y n n₀ j w m₀ c₀
  by_contra! H
  have T₀ : U ≠ 0 := s.no_center _
  have V := norm_pos_iff.mpr T₀
  have J := closedBall_subset_closedBall (x:=U*o)
    (mul_le_mul_of_nonneg_left (min_le_right ρ r) V.le)
  obtain ⟨Y,G,E,B⟩ := k z y n n₀ j (J w) (J m₀) c₀ H
  have A (x : ℂ) (q : x ∈ closedBall (U*o) (‖U‖*min ρ r)) : dist (x/U) o ≤ ρ := by
    rw [Plane.shifted T₀,div_le_iff₀ V,mul_comm ρ]
    exact (mem_closedBall.mp q).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) V.le)
  apply f
  refine ⟨z/U,y/U,A z w,A y m₀,n,n₀,?_⟩
  change Avoid c U (U*(z/U)) n (resolution m) ∧ ‖deriv ((quad c)^[n]) (U*(z/U))‖ < 10^20 ∧
    ∃ g, Lift c g (U*(y/U)) n (‖U‖*(2*resolution m)) ∧ g (U*(y/U)) = U*(z/U)
  rw [mul_div_cancel₀ _ T₀,mul_div_cancel₀ _ T₀]
  refine ⟨fun i b ↦ le_trans (mul_le_mul_of_nonneg_right M.le V.le) (c₀ i b),
    by linarith only [Y],G,recenter E (mul_pos V (by have := resolution_pos m;positivity)) ?_,B⟩
  rw [dist_self,add_zero]
  linarith only [mul_lt_mul_of_pos_left Z V,mul_pos V v]

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
