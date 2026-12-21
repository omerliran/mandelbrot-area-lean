module

public import MandelbrotArea.RimReturnPlaneStillCost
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
# Two simultaneous budgets at a shielded time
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
namespace Still
open Revisit Pivot

public lemma shield_disk (b : 1 ≤ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {c : ℂ} {k i : ℕ}, InfiniteReturns c →
      Shielded c k B → i ≤ k →
      ∃ r, r^2*D = ‖critical k c‖^2 ∧ LastDisk.Clear c i r ∧
        InjOn ((quad c)^[i]) (ball c (4*r^2)) := by
  obtain ⟨A,t,L⟩ := FlightWindow.source b
  let D := max (4*A) (2*B*LastDisk.width)
  have J : 4*A ≤ D := le_max_left ..
  have F : 2*B*LastDisk.width ≤ D := le_max_right ..
  have u : 1 ≤ D := by linarith only [t,J]
  have v := one_pos.trans_le u
  refine ⟨D,u,?_⟩
  intro c k i s U I
  let r := √(‖critical k c‖^2/D)
  have p := norm_pos_iff.mpr (s.no_center k)
  have y : 0 < r := by unfold r; positivity
  have d : r^2*D = ‖critical k c‖^2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ v.ne']
  refine ⟨r,d,⟨y,?_⟩,(L s U le_rfl).injective I |>.mono (ball_subset_ball ?_)⟩
  · intro j l z Z
    have a := one_pos.trans_le b
    apply lt_of_mul_lt_mul_left _ a.le
    linarith only [mul_le_mul_of_nonneg_right F (sq_nonneg r),U j (l.le.trans I) z Z,d,
      sq_pos_of_pos p]
  rw [le_div_iff₀ (one_pos.trans_le t)]
  linarith only [mul_le_mul_of_nonneg_right J (sq_nonneg r),d]

/-- A common motion estimate on all earlier levels of a shielded orbit,
including the terminal level, with two separate budgets. -/
public theorem cost (b : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a : ℂ} {k i : ℕ} {S T : ℝ},
      InfiniteReturns c → Shielded c k B → i ≤ k →
      (∀ j ≤ i, ‖partialSum c (j+1)‖ ≤ S) →
      K*weights c i*dist a c ≤ T*‖critical k c‖^2 →
      K*S*dist a c*Real.exp T ≤ ‖critical k c‖^2 →
      ‖critical i a-critical i c‖ ≤ K*S*dist a c*Real.exp T*‖dyn c i‖ := by
  obtain ⟨K,q,G⟩ := signed_disk
  obtain ⟨D,t,H⟩ := shield_disk b
  have p := one_pos.trans_le t
  refine ⟨D*K,one_le_mul_of_one_le_of_one_le t q,?_⟩
  intro c a k i S T s U I F X Y
  obtain ⟨r,R,A,M⟩ := H s U I
  rw [← R] at X Y
  have l : 0 ≤ S := (norm_nonneg _).trans (F i le_rfl)
  apply (G (T:=T) s A M F ?_ ?_).trans
  · have J : 0 ≤ K*S*dist a c*Real.exp T*‖dyn c i‖ := by
      have := one_pos.trans_le q
      positivity
    linarith only [le_mul_of_one_le_left J t]
  · apply le_of_mul_le_mul_left _ p
    linarith only [X]
  · apply le_of_mul_le_mul_left _ p
    linarith only [Y]
end Still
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
