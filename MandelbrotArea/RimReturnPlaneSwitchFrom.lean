module

public import MandelbrotArea.RimReturnPlaneSwitchInto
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
# A bounded inverse to the change of homogeneous coordinate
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

public lemma solve (z₀ : 0 ≤ M) (r : ρ ≤ 2*M) (k : 0 < K)
    (P : 100000*K*M ≤ 1) (b₀ : ‖b‖ ≤ K) (p₀ : ‖p‖ ≤ K*ρ)
    (x₀ : ‖x‖ ≤ 4*M) (z₁ : ‖z‖ ≤ 7*M) :
    ∃ u, Represents b p x z u 0 ∧ ‖u‖ ≤ ‖z-x‖+200*K*M^2 := by
  let u := ((1-p)*z-x)/(1+b*z)
  have d : ‖b*z‖ ≤ 7*K*M := by
    rw [norm_mul]
    exact (mul_le_mul b₀ z₁ (norm_nonneg _) k.le).trans_eq (by ring)
  have v : 1-‖b*z‖ ≤ ‖1+b*z‖ := by simpa using norm_sub_norm_le (1:ℂ) (-(b*z))
  have h : 1/2 ≤ ‖1+b*z‖ := by linarith only [d,v,P,mul_nonneg k.le z₀]
  have a := norm_pos_iff.mp (by linarith only [h] : 0 < ‖1+b*z‖)
  have j : u*(1+b*z)=(1-p)*z-x := div_mul_cancel₀ _ a
  refine ⟨u,?_,?_⟩
  · unfold Represents
    linear_combination -j
  have m : ‖u‖ ≤ 24*M := by
    have p₁ := p₀.trans (mul_le_mul_of_nonneg_left r k.le)
    have n := norm_sub_le (1:ℂ) p
    rw [norm_one] at n
    have w := norm_sub_le ((1-p)*z) x
    rw [norm_mul] at w
    have l := congrArg norm j
    rw [norm_mul] at l
    linarith only [l,w,x₀,mul_le_mul_of_nonneg_left h (norm_nonneg u),
      mul_le_mul (show ‖1-p‖ ≤ 8/7 by linarith only [n,p₁,P]) z₁
        (norm_nonneg _) (by norm_num),z₀]
  have f := mul_le_mul m d (norm_nonneg _) (by positivity)
  have g := mul_le_mul (p₀.trans (mul_le_mul_of_nonneg_left r k.le))
    z₁ (norm_nonneg _) (by positivity)
  have T := norm_sub_le (z-x) (p*z+u*(b*z))
  rw [show z-x-(p*z+u*(b*z))=u by linear_combination -j] at T
  have l := norm_add_le (p*z) (u*(b*z))
  rw [norm_mul,norm_mul u] at l
  linarith only [T,l,f,g,mul_nonneg k.le (sq_nonneg M)]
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
