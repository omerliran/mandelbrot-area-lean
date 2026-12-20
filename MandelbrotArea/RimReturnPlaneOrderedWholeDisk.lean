module

public import MandelbrotArea.RimReturnPlaneOrderedTestPoint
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
# Simultaneous returns from a whole disk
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

/-- All points in the inner disk make at least M+1 visits to a
fixed enlargement, before their first encounter with zero. -/
@[expose] public def frequent_disk (c u o : ℂ) (r : ℝ) (M : ℕ) :=
  ∃ n : ℕ, ∀ x ∈ closedBall (u*o) (‖u‖*r),
    M < (look c (u*o) x n (2*(‖u‖*r))).card

public lemma larger (p : 0 < R) (m : y ∈ closedBall w R) :
    look c y x n R ⊆ look c w x n (2*R) := by
  intro q g
  obtain ⟨i,h,a,b⟩ := Finset.mem_filter.mp g
  refine Finset.mem_filter.mpr ⟨i,h,?_,b⟩
  apply mem_ball.mpr
  linarith only [mem_ball.mp a,mem_closedBall.mp m,p,dist_triangle ((quad c)^[q] x) y w]

/-- A local failure requires arbitrarily many returns from every
point of a whole disk, including points which eventually escape. -/
public theorem all_points (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Fine (L:Filter ι) c κ₀ B T η)
    (g : o ∈ failures (L:Filter ι) c κ₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r → ∀ M : ℕ,
      ∀ᶠ i in (L:Filter ι), frequent_disk c (critical (κ₀ i) c) o d M := by
  obtain ⟨ρ,p,F⟩ := h.after s b t e g.1
  obtain ⟨R,d,H⟩ := g.1
  let r := min R ρ/1025
  have P : 0 < r := by unfold r;positivity
  have E : 1025*r = min R ρ := by unfold r; ring
  have q : 1025*r ≤ ‖o‖ := E.le.trans ((min_le_left _ _).trans H.exists.choose_spec.1)
  refine ⟨r,P,?_⟩
  intro d v u M
  obtain ⟨α,a,G⟩ := persistent L g v
  obtain ⟨A,_,Z⟩ := forward_mark b a M
  filter_upwards [F A,G,h 1 one_pos] with i w j m
  obtain ⟨z,n,t,_,l,k,b₀⟩ := j
  have X := mul_pos (norm_pos_iff.mpr (s.no_center (κ₀ i))) v
  refine ⟨n,?_⟩
  intro x y
  by_contra! Y
  have A₁ := mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 1025)
  have A₂ := A₁.trans (E.le.trans (min_le_right ..))
  have U := (Finset.card_le_card (larger (c:=c) (n:=n) (x:=x) X l)).trans Y
  obtain ⟨f,a₁,a₂⟩ := Z s m.1 v (A₁.trans q) t (fun _ j ↦ w _ (j.trans A₂)) l k y U
  exact b₀ ⟨f,recenter a₁ X (by rw [dist_self];linarith only [X]),a₂⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
