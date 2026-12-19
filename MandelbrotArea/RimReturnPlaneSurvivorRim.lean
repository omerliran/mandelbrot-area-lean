module

public import MandelbrotArea.RimReturnPlaneSurvivorBranch
public import MandelbrotArea.BackwardProtected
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
# A deep precritical point moves each cut to the rim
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


namespace BranchAt
variable (h₁ : BranchAt c y R i f g)
include h₁

public lemma nonsingular (w₀ : w ∈ Renorm.disk) :
    mulAt c (g w) i ≠ 0 := by
  have d := (state c (g w) i).2.comp w (h₁.source.ana _ w₀).differentiableAt.hasDerivAt
  have a := (h₁.target.ana _ w₀).differentiableAt.hasDerivAt.const_add y
  have h : mulAt c (g w) i * deriv g w = deriv f w := (d.congr_of_eventuallyEq (show (fun z ↦ y+f z) =ᶠ[𝓝 w] (quad c)^[i] ∘ g from by
    filter_upwards [isOpen_ball.mem_nhds w₀] with z v
    exact (h₁.solves z v).symm)).unique a
  intro e
  rw [e,zero_mul] at h
  exact (h₁.target.inj.deriv_ne_zero isOpen_ball w₀ (h₁.target.ana _ w₀)) h.symm

public lemma omitted (j₀ : z ∈ g '' Renorm.disk) (l : j < i) :
    (quad c)^[j] z ≠ 0 := by
  obtain ⟨x,m,rfl⟩ := j₀
  intro e
  apply h₁.nonsingular m
  have x₀ : point c (g x) j = 0 := e
  clear h₁
  induction i,l using Nat.le_induction with
  | base => rw [mulAt_step,x₀,mul_zero,zero_mul]
  | succ i _ ih => rw [mulAt_step,ih,mul_zero]

public lemma hole (p : 1024*R ≤ ‖y‖)
    (D : After c k A i) :
    ∃ z ∉ g '' Renorm.disk, A*dist z c < ‖critical k c‖^2 := by
  obtain ⟨j,_,a,z,q,u⟩ := D
  refine ⟨z,?_,u⟩
  intro t
  rcases a.eq_or_lt with e|e
  · have s := h₁.inside t
    rw [← e,q,mem_ball,dist_zero_left] at s
    exact s.not_ge p
  exact h₁.omitted t e q

public lemma rim (p : 1024*R ≤ ‖y‖)
    (m : v ∈ Renorm.disk) (t : g v = c) (a : 0 < A)
    (b : 10^103*‖critical k c‖^2 ≤ A*dist (g 0) c)
    (d : After c k A i) :
    1-‖v‖ ≤ (1/10^25)^2 := by
  by_contra! e
  obtain ⟨z,q,l⟩ := h₁.hole p d
  have H := h₁.source.opposite q (mem_ball_zero_iff.mp m)
  rw [t,dist_comm c] at H
  have Y := H.trans (mul_le_mul_of_nonneg_right (Backward.edge_stretch m e) dist_nonneg)
  have u := mul_le_mul_of_nonneg_left ((dist_triangle (g 0) z c).trans
    (add_le_add_left Y _)) a.le
  linarith only [u,b,l,sq_nonneg ‖critical k c‖]

end BranchAt

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
