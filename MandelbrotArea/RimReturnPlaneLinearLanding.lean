module

public import MandelbrotArea.RimReturnPlaneLinearTogether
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# The entire previous orbit enters through a single square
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Linear

/-- The variable cost of starting just after a return. -/
public lemma restart (a c : ℂ) (i n : ℕ) :
    dist (critical (i+1) a) c + weights c n*dist a c ≤
    ‖critical i a‖^2 + 2*(weights c n*dist a c) := by
  have H : dist (critical (i+1) a) a = ‖critical i a‖^2 := by
    change dist ((critical i a)^2+a) a = _
    rw [dist_eq_norm,add_sub_cancel_right,norm_pow]
  linarith only [H,dist_triangle (critical (i+1) a) a c,
    le_mul_of_one_le_left (dist_nonneg (x:=a) (y:=c)) (weights_one c n)]

/-- The quadratic leading term at any return of a nearby parameter.
No assumption on the part of the orbit preceding the return. -/
public theorem landing (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (v : 1 ≤ L) (e : 0 < ε) (N : ℕ) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k h : ℕ}, Shielded c k B →
      ‖critical k c‖ < d → Absent c k h A η →
      ∀ n ≤ N*(h+1), ∀ (a : ℂ) (i : ℕ),
        ‖critical i a‖^2 + weights c n*dist a c ≤ L*‖critical k c‖^2 →
        ‖critical (n+(i+1)) a-critical n c -
          dyn c n*((critical i a)^2+partialSum c (n+1)*(a-c))‖ ≤
            ε*((‖critical i a‖^2+weights c n*dist a c)*‖dyn c n‖) := by
  obtain ⟨A,η,d,u,p,q,G⟩ := together s f b
    (show 1 ≤ 2*L by linarith only [v]) (half_pos e) N
  refine ⟨A,η,d,u,p,q,?_⟩
  intro k h U Y Z n m a i D
  have J := restart a c i n
  have R := G U Y Z n m a (critical (i+1) a) (by
    linarith only [J,D,sq_nonneg ‖critical i a‖])
  have E : critical (n+(i+1)) a = (quad a)^[n] (critical (i+1) a) := by
    rw [critical_eq,iterate_add_apply,critical_eq]
  rw [E,show (critical i a)^2+partialSum c (n+1)*(a-c) =
    critical (i+1) a-c+(partialSum c (n+1)-1)*(a-c) by
      change _ = (critical i a)^2+a-c+_
      ring]
  refine R.trans ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left J e.le,
    mul_nonneg e.le (sq_nonneg ‖critical i a‖)]
end Linear
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
