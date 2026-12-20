module

public import MandelbrotArea.RimReturnPlaneOrderedDescent
public import MandelbrotArea.RimReturnPlaneContinuationSimultaneous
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
# Many suffixes with common target and controlled derivatives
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
/-- The endpoint of the shorter obstruction stays near the original
observation. Its inverse radius may be smaller by a power of two. -/
@[expose] public def many (c u o : ℂ) (R α : ℝ) (N : ℕ) :=
  ∃ z y : ℂ, ∃ n : ℕ, ∃ r : ℝ, 0 < r ∧ 4096*r ≤ R ∧
    z ∈ closedBall (u*o) (‖u‖*R) ∧ y ∈ closedBall (u*o) (‖u‖*R) ∧
    obstruction c u z y n r α N

public lemma many.move (v : u ≠ 0) (h : many c u o d α N)
    (k : d + dist o x ≤ R) (l : A ≤ α) :
    many c u x R A N := by
  obtain ⟨z,y,n,r,a,b,g,j,p,m,e,s₀,t⟩ := h
  have i : closedBall (u*o) (‖u‖*d) ⊆ closedBall (u*x) (‖u‖*R) := by
    apply closedBall_subset_closedBall'
    rw [Continuation.dilate,← mul_add]
    exact mul_le_mul_of_nonneg_left k (norm_pos_iff.mpr v).le
  exact ⟨z,y,n,r,a,by linarith only [b,k,dist_nonneg (x:=o) (y:=x)],i g,i j,p,m,
    fun h w ↦ (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (e h w),s₀,t⟩

public lemma nearby (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Duo.Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ Continuation.failures (L:Filter ι) c κ₀) (p : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ N : ℕ, ∀ᶠ i in (L:Filter ι),
      ∀ x ∈ ball o (R/2), many c (critical (κ₀ i) c) x R α N := by
  obtain ⟨ρ,a,H⟩ := h.after s b t e g.1
  obtain ⟨w,j,U⟩ := g.1
  let d := min (min ρ w) (R/2) / 4096
  have D : 0 < d := by unfold d;positivity
  have Y : 4096*d = min (min ρ w) (R/2) := by unfold d;ring
  have Z := Y.le.trans (min_le_right ..)
  have J := Y.le.trans (min_le_left ..)
  have M := J.trans ((min_le_right ρ w).trans U.exists.choose_spec.1)
  obtain ⟨α,u,F⟩ := Continuation.persistent L g D
  refine ⟨α,u,?_⟩
  intro N
  obtain ⟨A,_,V⟩ := neighborhood b u N
  filter_upwards [F,H A,h 1 one_pos] with i v l n x m
  obtain ⟨z,k,k₀,X,P,Q,G⟩ := v
  have B₀ := V s n.1 M (fun _ t ↦ l _ (t.trans (J.trans (min_le_left ..))))
  have r₀ := norm_pos_iff.mpr (s.no_center (κ₀ i))
  obtain ⟨k',_,y,d',a',b',m',g'⟩ := descent s B₀ k₀ D le_rfl rfl Q
    (by linarith only [mem_closedBall.mp P]) G
  have z₀ := mul_le_mul_of_nonneg_left Z r₀.le
  have H₀ : many c (critical (κ₀ i) c) o (R/2) α N := by
    refine ⟨z,y,k',d',a',by linarith only [b',Z],?_,?_,g'⟩
    · rw [mem_closedBall]
      linarith only [z₀,mem_closedBall.mp X,mul_pos r₀ D]
    rw [mem_closedBall]
    linarith only [z₀,m',mul_pos r₀ D]
  exact H₀.move (s.no_center _) (by linarith only [mem_ball.mp m,dist_comm o x]) le_rfl

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
