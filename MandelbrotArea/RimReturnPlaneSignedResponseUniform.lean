module

public import MandelbrotArea.RimReturnPlaneSignedResponseControl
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
# Arbitrary accuracy despite a large sum of absolute velocities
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

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

/-- Uniform linearization including the last label. Every earlier
relative displacement, including its linear term, is small. -/
public theorem uniform (b : 1 ≤ B) (e : 0 < ε) (M : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ {c : ℂ} {k n : ℕ} {L : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → Data c k n L M θ →
      ∀ {a w : ℂ}, dist a c ≤ L → dist w a ≤ θ*‖critical k c‖^2 →
        (∀ i ≤ n, ‖(quad a)^[i] w-critical i c-tangent c a i‖ ≤ ε*‖critical i c‖) ∧
        (∀ i < n, ‖(quad a)^[i] w-critical i c‖ ≤ 2*ε*‖critical i c‖) ∧
        ‖(quad a)^[n] w-critical n c-tangent c a n‖ ≤
          C*(θ*‖critical k c‖^2)*‖dyn c n‖ := by
  obtain ⟨A,o,H⟩ := FlightWindow.source b
  have u := one_pos.trans_le o
  have v := const_pos A M
  let θ := min (1/(1024*A*constant A M)) (min (ε/(8*A*constant A M)) (ε^2/(8*A)))
  have q : 0 < θ := by unfold θ;positivity
  have h : 1024*A*constant A M*θ ≤ 1 :=
    (le_div_iff₀' (by positivity)).mp (min_le_left ..)
  have t : 8*A*constant A M*θ ≤ ε :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right ..).trans (min_le_left ..))
  have r : 8*A*θ ≤ ε^2 :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨θ,2*constant A M,q,by positivity,?_⟩
  intro c k n L s U j d a w p g
  have Ω := H s U (norm_nonneg _)
  have Y (i) (I : i ≤ n) := relative Ω j d q h t I p g
  refine ⟨Y,?_,(normalized Ω j d q h le_rfl p g).trans_eq (by ring)⟩
  intro i I
  have G := norm_sub_norm_le ((quad a)^[i] w-critical i c) (tangent c a i)
  rw [tangent,norm_mul,← dist_eq_norm a c,slope_eq s] at G
  have K : dist a c*‖velocity c i‖ ≤ ε :=
    (mul_le_mul_of_nonneg_right p (norm_nonneg _)).trans
      (le_of_sq_le_sq ((earlier Ω j d I).trans r) e.le)
  unfold tangent at Y
  linarith only [G,Y i I.le,mul_le_mul_of_nonneg_right K (norm_nonneg (critical i c))]
end Signed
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
