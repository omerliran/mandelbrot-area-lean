module

public import MandelbrotArea.RimReturnPlaneOscillationNearby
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
# Growth of signed sums at a common parameter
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
namespace Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}

/-- Although the two signed sums are small at the base point,
they are both large at a common nearby parameter. Their sizes at
that point differ by a definite factor. -/
public theorem excursion (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) (l : 0 < ρ) :
    ∃ γ K d : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < K ∧ 0 < d ∧
      ∀ {k i j : ℕ} {R : ℝ}, Moving c k i j B T L α ε R d →
        ∃ a ∈ closedBall c (ρ*R),
          K*‖critical k c‖^2 < R*‖partialSum a (j+1)‖ ∧
          (1+γ)*‖partialSum a (j+1)‖ ≤ ‖partialSum a (i+1)‖ ∧
          ∀ n ≤ k, dyn a n ≠ 0 ∧ ‖(dyn a n)⁻¹-(dyn c n)⁻¹‖ ≤ ‖dyn c n‖⁻¹ := by
  obtain ⟨γ,_,A,d,o,w,_,h,q,_,H⟩ := limits s f b t u p v e
  obtain ⟨δ,d₀,m,y,z,N⟩ := nearby s f b t u p v e o w
  obtain ⟨η,d₁,r,x,F⟩ := Oscillation.slope s f b t u p v e (lt_min l m)
    (le_trans (min_le_right ..) (by linarith only [y]))
  obtain ⟨d₂,j₀,G⟩ := match_deriv s f b t u (show 0 < γ*η/8 by positivity)
  have g := one_pos.trans_le h
  refine ⟨γ/4,η/(2*A),min (min d d₀) (min d₁ d₂),by positivity,by linarith only [w],
    by positivity,lt_min (lt_min q z) (lt_min x j₀),?_⟩
  intro k i j R P
  have P₀ := relax P (min_le_left ..)
  have P₁ := relax P (min_le_right ..)
  obtain ⟨_,X,Y,_⟩ := H (relax P₀ (min_le_left ..))
  obtain ⟨a,C,E⟩ := F (relax P₁ (min_le_left ..))
  have D := closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (min_le_right ..) P.pos.le) C
  have U := N (relax P₀ (min_le_right ..)) a D
  obtain ⟨I,I₀,_⟩ := U i (P.first.le.trans P.last)
  obtain ⟨J,J₀,_⟩ := U j P.last
  obtain ⟨M,W⟩ := maintain o w X I₀ J₀
  have L₀ := G (relax P₁ (min_le_right ..)) a (closedBall_subset_closedBall
    (by linarith only [mul_le_mul_of_nonneg_right y P.pos.le]) D)
  obtain ⟨Q,Z⟩ := Oscillation.split o w (norm_pos_iff.mpr (s.no_center k)) h
    P.pos I J M (by linarith only [Y,mul_le_mul_of_nonneg_left W (norm_nonneg (critical k c))]) E L₀
  exact ⟨a,closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
    (min_le_left ..) P.pos.le) C,Q,Z,fun n V ↦ ⟨(U n V).1,(U n V).2.2⟩⟩
end Oscillation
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
