module

public import MandelbrotArea.RimReturnPlaneSeparatorDisk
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
# Slow zeros from a regular boundary value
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

/-- A finite boundary pair whose target avoids the limiting
postcritical set forces slow zeros arbitrarily close to the source. -/
public theorem nearby_root
    (s : InfiniteReturns c) (t : ∀ᶠ i in l, ν₀ i+1 ≤ κ₀ i)
    (e : 0 < ε) (b : 0 < K)
    (g : ∀ᶠ i in l, (∀ j ≤ κ₀ i, ε ≤ dist (critical j c/critical (κ₀ i) c) y) ∧
        ∀ w ∈ ball y ε, ∀ n : ℕ, 0 < n → n ≤ κ₀ i →
          Landing c (critical (κ₀ i) c) n w K)
    (n : x ∉ sheet l (segment c κ₀ ν₀ Z₁))
    (j : Plane.Pair (sheet l (segment c κ₀ ν₀ Z₁)) f x y)
    (v : ∀ z ∈ sheet l (segment c κ₀ ν₀ Z₁),
      Regular l (segment c κ₀ ν₀ Z₁) f z ∧
      Regular l (deriv ∘ segment c κ₀ ν₀ Z₁) (deriv f) z) (p : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∃ w,
      segment c κ₀ ν₀ Z₁ i w = 0 ∧ dist w x < r ∧
      ‖deriv (segment c κ₀ ν₀ Z₁ i) w‖ ≤ C := by
  let M := K/(r/2)+1
  have D : 0 < M := by unfold M; positivity
  obtain ⟨z,m,A,B⟩ := j.hit
    (inter_mem (ball_mem_nhds x (half_pos p)) (ball_mem_nhds x
      (show 0 < ε/2/(4*M) by positivity)))
    (ball_mem_nhds y (half_pos e))
  have W : M ≤ ‖deriv f z‖ := by
    refine le_of_not_gt fun w ↦ n (segment_disk s t e D (g.mono (fun _ h ↦ h.1))
      m (v z m).1 (v z m).2 (mem_ball.mp B) w ?_)
    rw [mem_ball,dist_comm]
    exact mem_ball.mp A.2
  have J : K/(r/2) < ‖deriv f z‖ := lt_of_lt_of_le (lt_add_one _) W
  have V := (v z m).1.comp (I:=id) (Z:=fun _ ↦ z) tendsto_id tendsto_const_nhds
  have U := (v z m).2.comp (I:=id) (Z:=fun _ ↦ z) tendsto_id tendsto_const_nhds
  have E : dist (f z) y < ε := (mem_ball.mp B).trans (half_lt_self e)
  refine ⟨K*(‖deriv f z‖+1),by positivity,?_⟩
  filter_upwards [g,t,(V.dist tendsto_const_nhds).eventually (gt_mem_nhds E),
    U.norm.eventually (lt_mem_nhds J),
    U.norm.eventually (gt_mem_nhds (lt_add_one _))] with i G T P Q R
  obtain ⟨w,H,X,Y⟩ := to_zero s κ₀ ν₀ Z₁ i (z:=z) b (half_pos p) Q
    (le_of_lt R) (G.2 _ (mem_ball.mpr P) _ (Nat.succ_pos _) T)
  exact ⟨w,H,by linarith only [dist_triangle w z x,X,mem_ball.mp A.1],Y⟩

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
