module

public import MandelbrotArea.RimReturnPlaneLinearResponseCriterion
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

import Mathlib.Analysis.Complex.Liouville
/-!
# Center distance from velocities strictly before the last label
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
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Tangent
open Coupling Concentration

public lemma no_jump (s : InfiniteReturns c) (j : ¬ Jump c k n C)
    (p : 0 ≤ C) (q : 0 ≤ K) (u : before c n ≤ K)
    (m : moment c n ≤ ‖critical k c‖^2*K^2) :
    speeds c n ≤ (97+√C)*K := by
  rw [speeds,Finset.sum_range_succ]
  change before c n + ‖velocity c n‖ ≤ _
  by_cases A : 96*before c n < ‖velocity c n‖
  · have W : ‖velocity c n‖ ≤ √C*K := by
      apply le_of_sq_le_sq _ (by positivity)
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k)))
      have L := lt_of_not_ge (fun v ↦ j ⟨A,v⟩)
      rw [mul_pow,Real.sq_sqrt p]
      linarith only [L,mul_le_mul_of_nonneg_left m p]
    linarith only [W,u,q]
  · linarith only [not_lt.mp A,u,mul_nonneg (Real.sqrt_nonneg C) q]

/-- Under failed coverage the terminal velocity can be removed
from the center-distance test, even when it is the only large one.
Only moments on the strict prefix occur in the new bound. -/
public theorem prior (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ θ C : ℝ, 0 < θ ∧ 1 ≤ C ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, ∀ {k : ℕ} {K : ℝ}, n ≤ k → Shielded c k B →
        (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖ ≤ T*‖critical k c‖) →
        0 < K → before c n ≤ K → moment c n ≤ ‖critical k c‖^2*K^2 →
        speeds c n ≤ C*K ∧ θ < proximity c n*K := by
  obtain ⟨C,p,H⟩ := jump_coverage b t
  obtain ⟨η,e,G⟩ := velocity_test b
  let A := 97+√C
  have z : 1 ≤ A := by unfold A;linarith only [Real.sqrt_nonneg C]
  have y := one_pos.trans_le z
  refine ⟨η/A,A,by positivity,z,?_⟩
  intro c s f
  filter_upwards [not_frequently.mp (mt (H s) f)] with n hn
  intro k K I U Y q D J
  have v := no_jump s (fun j ↦ hn ⟨k,I,U,Y,j⟩) p.le q.le D J
  refine ⟨v,?_⟩
  have F := sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k))
  have L : ‖critical k c‖^2*moment c n ≤ (‖critical k c‖^2*(A*K))^2 := by
    have M := pow_le_pow_left₀ q.le (le_mul_of_one_le_left q.le z) 2
    exact (mul_le_mul_of_nonneg_left J F.le).trans (by
      linarith only [mul_le_mul_of_nonneg_left M (sq_nonneg (‖critical k c‖^2))])
  have X := G s U I (mul_pos F (mul_pos y q)) (mul_le_mul_of_nonneg_left v F.le) L
  rw [div_lt_iff₀ y]
  apply lt_of_mul_lt_mul_left _ F.le
  change η*‖critical k c‖^2 < ‖critical k c‖^2*(A*K)*proximity c n at X
  linarith only [X]
end Tangent
end Allowance
end Intervals
end Response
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
