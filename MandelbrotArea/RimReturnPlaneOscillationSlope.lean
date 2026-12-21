module

public import MandelbrotArea.RimReturnPlaneOscillationLimits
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
# Large slope within any fixed relative radius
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

/-- Movement on a compact fraction of a parameter disk forces
large parameter derivative on any smaller positive fraction. -/
public theorem slope (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε)
    (q : 0 < δ) (w : δ ≤ 1) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧
      ∀ {k i j : ℕ} {R : ℝ}, Moving c k i j B T L α ε R d →
        ∃ a ∈ closedBall c (δ*R), η*‖critical k c‖ < R*‖deriv (critical j) a‖ := by
  obtain ⟨β,l,y⟩ := exists_between v
  have h := p.trans l
  obtain ⟨M,d,m,x,H⟩ := Still.outer s f b t u h y
  obtain ⟨η,o,F⟩ := Still.interpolate (div_pos p h) ((div_lt_one h).mpr l) q m e
  refine ⟨η,d,o,x,?_⟩
  intro k i j R P
  by_contra! Z
  obtain ⟨a,A,E⟩ := P.motion
  have r := P.pos
  have L₀ := mul_le_of_le_one_left r.le y.le
  have g (z) (N : z ∈ closedBall c (δ*R)) :
      ‖deriv (critical j) z‖ ≤ η*‖critical k c‖/R := by
    rw [le_div_iff₀ r,mul_comm]
    exact Z _ N
  apply E.not_ge
  apply F (F:=fun z ↦ critical j z-critical j c) (mul_pos h r) (norm_nonneg _)
    ((critical_entire j).sub_const _)
  · intro z V
    exact H P.shield P.small P.last P.bound
      ((mem_closedBall.mp V).trans (mul_le_mul_of_nonneg_left P.center h.le))
      ((mul_le_mul_of_nonneg_left ((mem_closedBall.mp V).trans L₀)
        (weights_pos c j).le).trans P.cost)
  · intro z V
    have C := mul_le_mul_of_nonneg_left L₀ q.le
    have D := (convex_closedBall ..).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ critical_entire j z) g (mem_closedBall_self (by positivity))
      (closedBall_subset_closedBall C V)
    apply D.trans
    rw [← dist_eq_norm]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((mem_closedBall.mp V).trans (C.trans (mul_le_of_le_one_left r.le w))) (by positivity))
    rw [div_mul_cancel₀ _ r.ne']
  rw [← mul_assoc,div_mul_cancel₀ _ h.ne']
  exact mem_closedBall.mp A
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
