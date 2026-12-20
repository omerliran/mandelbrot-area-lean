module

public import MandelbrotArea.RimReturnPlaneOrderedPair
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
# A common twice punctured region for the inverse charts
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

@[expose] public def region (c y p q : ℂ) (R : ℝ) :=
  ball c (3+2*‖c‖+‖y‖+1024*R) \ {p,q}

public lemma region_open (c y p q : ℂ) (R : ℝ) : IsOpen (region c y p q R) :=
  isOpen_ball.sdiff (Set.Finite.isClosed (by simp))

public lemma base_mem (s : InfiniteReturns c) (v : 0 < R)
    (p : (quad c)^[j] p₀ = 0) (q : (quad c)^[k] q₁ = 0) :
    c ∈ region c y p₀ q₁ R := by
  refine ⟨mem_ball_self (by positivity),?_⟩
  rintro (rfl|u)
  · exact s.no_center j ((critical_eq _ _).trans p)
  change c = q₁ at u
  subst q₁
  exact s.no_center k ((critical_eq _ _).trans q)

public lemma chart_out (h : BranchAt c y R i f g)
    (p : 1024*R ≤ ‖y‖) (l : j ≤ i) (q : (quad c)^[j] v = 0) :
    v ∉ g '' Renorm.disk := by
  intro w
  rcases l.eq_or_lt with rfl|e
  · have H := h.inside w
    rw [q,mem_ball,dist_zero_left] at H
    exact H.not_ge p
  exact h.omitted w e q

public lemma chart_region (h : BranchAt c y R i f g)
    (v : 0 < R) (u : 1024*R ≤ ‖y‖) (a : j ≤ i) (p : (quad c)^[j] p₀ = 0)
    (b : k ≤ i) (q : (quad c)^[k] q₁ = 0) :
    MapsTo g Renorm.disk (region c y p₀ q₁ R) := by
  intro x m
  have z : g x ∈ g '' Renorm.disk := ⟨x,m,rfl⟩
  refine ⟨?_,?_⟩
  · rw [mem_ball,dist_eq_norm]
    apply (norm_sub_le _ _).trans_lt
    by_cases H : 2+‖c‖ ≤ ‖g x‖
    · have d := h.inside z
      linarith only [outside_orbit c H i,mem_ball.mp d,dist_triangle_right ((quad c)^[i] (g x)) 0 y,
        dist_zero_right ((quad c)^[i] (g x)),dist_zero_left y,norm_nonneg c]
    linarith only [H,norm_nonneg y,v]
  rintro (d|d)
  · exact chart_out h u a p (d ▸ z)
  change g x = q₁ at d
  exact chart_out h u b q (d ▸ z)

/-- In this order of indices the overlap only looks at the past of
the endpoint. -/
public lemma disjoint_past (h : Encounter c y z n R i g v)
    (b : Encounter c y z n R j f w) (e : i < j)
    (u : (quad c)^[n-(j-i)] z ∉ ball y (1024*R)) : f 0 ∉ g '' Renorm.disk := by
  obtain ⟨_,H⟩ := h.branch
  intro q
  apply u
  have L := b.time
  rw [show n-(j-i)=i+(n-j) by omega,iterate_add_apply,← b.orbit]
  exact H.inside q

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
