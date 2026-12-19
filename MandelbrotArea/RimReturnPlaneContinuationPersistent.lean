module

public import MandelbrotArea.RimReturnPlaneContinuationScale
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
# Persistent obstructions on neighborhoods of each failed center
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


open Duo Survivor

/-- A return to a prescribed observation disk with positive clearance,
a failed lift and arbitrarily little independent probability mass. -/
@[expose] public def difficult (c u o : ℂ) (d α ε : ℝ) :=
  ∃ z : ℂ, ∃ n : ℕ, 0 < n ∧
    let y := (quad c)^[n] z
    z ∈ closedBall (u*o) (‖u‖*d) ∧ y ∈ closedBall (u*o) (‖u‖*d) ∧
      Avoid c u z n α ∧ (¬∃ G, Lift c G y n (‖u‖*d) ∧ G y = z) ∧
      heavy c y z n (‖u‖*d) ε

public lemma difficult.move (v : u ≠ 0) (h : difficult c u o d α ε)
    (p : 0 < d) (l : d + dist o x ≤ R) (m : A ≤ α) : difficult c u x R A ε := by
  obtain ⟨z,n,t,b,y,q,f,g⟩ := h
  have i := norm_pos_iff.mpr v
  have j : ‖u‖*d ≤ ‖u‖*R := mul_le_mul_of_nonneg_left
    (by linarith only [l,dist_nonneg (x:=o) (y:=x)]) i.le
  have K : closedBall (u*o) (‖u‖*d) ⊆ closedBall (u*x) (‖u‖*R) := by
    apply closedBall_subset_closedBall'
    rw [dilate,← mul_add]
    exact mul_le_mul_of_nonneg_left l i.le
  refine ⟨z,n,t,K b,K y,fun w e ↦ (mul_le_mul_of_nonneg_right m i.le).trans (q w e),
    ?_,increase g j⟩
  rintro ⟨G,H,E⟩
  exact f ⟨G,recenter H (mul_pos i p) (by rwa [dist_self,add_zero]),E⟩

public lemma persistent (L : Ultrafilter ι) (g : o ∈ failures (L:Filter ι) c κ₀)
    (p : 0 < d) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ i in (L:Filter ι),
      let u := critical (κ₀ i) c
      ∃ z : ℂ, ∃ n : ℕ, 0 < n ∧
        let y := (quad c)^[n] z
        z ∈ closedBall (u*o) (‖u‖*d) ∧ y ∈ closedBall (u*o) (‖u‖*d) ∧
        Avoid c u z n α ∧ ¬∃ G, Lift c G y n (‖u‖*d) ∧ G y = z := by
  by_contra! h
  apply g.2
  refine ⟨g.1,d,p,?_⟩
  intro a b
  filter_upwards [h a b] with i u v z n t j k f
  by_contra w
  exact u ⟨z,n,t,j,k,f,fun G r e ↦ w ⟨G,r,e⟩⟩

public theorem around (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ failures (L:Filter ι) c κ₀) (p : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (L:Filter ι),
      ∀ x ∈ ball o (R/2), difficult c (critical (κ₀ i) c) x R α ε := by
  obtain ⟨r,v,H⟩ := heavy_inverse s b t e h g.1
  let d := min r (R/2)
  have u : 0 < d := lt_min v (half_pos p)
  obtain ⟨α,a,E⟩ := persistent L g u
  refine ⟨α,a,?_⟩
  intro ε j
  filter_upwards [H _ a _ j,E] with i k M x l
  obtain ⟨z,n,n₀,X,Y,A,J⟩ := M
  have F : difficult c (critical (κ₀ i) c) o d α ε :=
    ⟨z,n,n₀,X,Y,A,J,k _ u (min_le_left _ _) _ _ n₀ Y A J⟩
  exact F.move (s.no_center _) u (by
    linarith only [show d ≤ R/2 from min_le_right _ _,dist_comm o x,mem_ball.mp l]) le_rfl

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
