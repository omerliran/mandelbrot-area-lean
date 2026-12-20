module

public import MandelbrotArea.RimReturnPlaneLagEnlarge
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
# Returning disks after extension of a local branch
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

public lemma local_lift (u : 0 < n) (p : 0 < r)
    (J : InjOn ((quad c)^[n]) (ball z r))
    (D : 1/2 ≤ ‖deriv ((quad c)^[n]) z‖) (a : (quad c)^[n] z = y) :
    ∃ g, Lift c g y n (r/8) ∧ g y = z := by
  subst y
  have H := (iterate_entire c n).mono (subset_univ (ball z r))
  have U : ball ((quad c)^[n] z) (r/8) ⊆ (quad c)^[n] '' ball z r :=
    (ball_subset_ball (by linarith only [mul_le_mul_of_nonneg_left D p.le])).trans
      (koebe_quarter' H J)
  refine ⟨invFunOn ((quad c)^[n]) (ball z r),⟨u,by positivity,?_,
    fun w h ↦ (invFunOn_pos (U h)).2⟩,J.leftInvOn_invFunOn (mem_ball_self p)⟩
  intro w h
  obtain ⟨x,m,rfl⟩ := U h
  exact inverse_analytic isOpen_ball J m (H x m)

/-- An inverse through the small disk can control the image of a
fixed disk in the source, independently of the small radius. -/
public lemma return_image (u : 0 < n) (p : 0 < r) (q : 0 < R)
    (J : InjOn ((quad c)^[n]) (ball z r))
    (D : 1/2 ≤ ‖deriv ((quad c)^[n]) z‖)
    (E : ‖deriv ((quad c)^[n]) z‖ ≤ 2)
    (a : (quad c)^[n] z = y)
    (k : ∀ i < n, critical i c ∈ ball y R → critical i c ∈ ball y (r/8)) :
    MapsTo ((quad c)^[n]) (ball z (R/8)) (ball y R) := by
  obtain ⟨f,F,v⟩ := local_lift u p J D a
  have W : ∃ g, Lift c g y n R ∧ g y = z := by
    rcases le_total (r/8) R with e|e
    · obtain ⟨g,G,w⟩ := enlarge F e k
      exact ⟨g,G,w.trans v⟩
    exact ⟨f,recenter F q (by simpa using e),v⟩
  obtain ⟨g,G,w⟩ := W
  have B := G.chain (mem_ball_self q)
  rw [w] at B
  have U : R/8 ≤ R*‖deriv g y‖/4 := by
    have l : 1 ≤ 2*‖deriv g y‖ := B.symm.trans_le (mul_le_mul_of_nonneg_right E (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left l q.le]
  intro x m
  rw [← w] at m
  obtain ⟨h,t,rfl⟩ := koebe_quarter' G.ana G.inj (ball_subset_ball U m)
  rwa [G.inv _ t]

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
