module

public import MandelbrotArea.RimReturnPlaneActiveFailure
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
# Necessary folding at all sufficiently late close or fast endpoints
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

namespace Riccati
open scoped ComplexConjugate
variable {b' g' u' v' y' p' s' q' z' : ℂ} {μ₀ : ℝ}
variable {d' a' v₁ : ℂ}
variable {X₅ Z₅ G₅ : ℕ → ℂ}

namespace Switch
variable {X₆ G₆ Z₆ : ℕ → ℂ} {Φ : ℕ → ℂ → ℂ}
variable {c₀ c₁ t₁ : ℝ}

namespace Active
open Response.Suffix
variable {Ψ : ℕ → ℕ → ℂ → ℂ} {J₇ J₈ L₇ : ℝ}

/-- A small terminal velocity and a nearby center force folding even
without assuming failure of coverage. -/
public theorem necessary (b : 1 ≤ B) (M : ℝ) :
    ∃ θ > (0:ℝ), ∀ {c : ℂ} {k n : ℕ},
      InfiniteReturns c → Shielded c k B → n ≤ k →
      proximity c n*weights c n ≤ M*‖critical k c‖^2 →
      9*proximity c n*‖velocity c n‖ ≤ 4 →
      ∃ i j, Failure c n i j θ (‖critical k c‖^2/θ) := by
  obtain ⟨θ,C,p,_,F⟩ := disk b (9*M)
  refine ⟨θ,p,?_⟩
  intro c k n s U I W v
  have d := proximity_pos s.exceptional_mem.2 n
  apply failure
  intro P
  have Z := Signed.far s (F s U I ⟨by positivity,by linarith only [W],P⟩) v
  linarith only [Z,d]

public theorem distance (b : 1 ≤ B) (t : 1 ≤ T) (M : ℝ) :
    ∃ θ > (0:ℝ), ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, ∀ {k : ℕ}, n ≤ k → Shielded c k B →
        (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖ ≤ T*‖critical k c‖) →
        proximity c n*weights c n ≤ M*‖critical k c‖^2 →
        ∃ i j, Failure c n i j θ (‖critical k c‖^2/θ) := by
  obtain ⟨θ,p,H⟩ := coverage b t (9*M)
  refine ⟨θ,p,?_⟩
  intro c s f
  filter_upwards [not_frequently.mp (mt (H s) f)] with n hn
  intro k I U Y W
  have d := proximity_pos s.exceptional_mem.2 n
  apply failure
  intro P
  exact hn ⟨k,I,9*proximity c n,U,Y,⟨by positivity,by linarith only [W],P⟩,
    Or.inr (by linarith only [d])⟩

public theorem peak (b : 1 ≤ B) (t : 1 ≤ T) (M : ℝ) :
    ∃ θ > (0:ℝ), ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, ∀ {k : ℕ}, n ≤ k → Shielded c k B →
        (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖ ≤ T*‖critical k c‖) →
        weights c n ≤ M*‖critical k c‖^2*‖velocity c n‖ →
        ∃ i j, Failure c n i j θ (‖critical k c‖^2/θ) := by
  obtain ⟨θ,p,H⟩ := coverage b t (4*M)
  refine ⟨θ,p,?_⟩
  intro c s f
  filter_upwards [not_frequently.mp (mt (H s) f)] with n hn
  intro k I U Y W
  have v : 0 < ‖velocity c n‖ := norm_pos_iff.mpr fun y ↦ by
    rw [y,norm_zero,mul_zero] at W
    exact (weights_pos _ _).not_ge W
  apply failure
  intro P
  apply hn
  refine ⟨k,I,4/‖velocity c n‖,U,Y,⟨by positivity,?_,P⟩,
    Or.inl (by rw [div_mul_cancel₀ _ v.ne'])⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ v]
  linarith only [W]
end Active
end Switch
end Riccati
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
