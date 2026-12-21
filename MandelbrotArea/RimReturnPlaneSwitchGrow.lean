module

public import MandelbrotArea.RimReturnPlaneSwitchCharge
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
# The two homogeneous coordinates at a general step cost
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

/-- One common multiplicative charge for the two coordinates. -/
public theorem grow (k : 1 ≤ K) (t : 0 < ρ) (m : ρ+‖u‖+‖w‖ ≤ M)
    (P : 4*K*M ≤ 1) (D₁ : ‖b'‖ ≤ K) (N₁ : ‖p'‖ ≤ K*ρ)
    (A : ‖a‖ ≤ 2*K*ρ) (V : ‖a‖ ≤ 5*K*‖y-x‖)
    (Z : ‖y-x‖*M ≤ L) (T : ‖v‖ ≤ 16*K*L) :
    1-a ≠ 0 ∧
    ρ+‖(u+v)/(1-a)‖+‖(w-a*p'+b'*v)/(1-a)‖ ≤ M+100*K^2*L := by
  have q := (small k t m P).1
  have o := one_pos.trans_le k
  have e := t.le.trans q
  have l : ‖a‖ ≤ 1/2 := by
    linarith only [P,A,mul_le_mul_of_nonneg_left q o.le]
  have r : 1-‖a‖ ≤ ‖1-a‖ := by simpa using norm_sub_norm_le (1:ℂ) a
  have p : 0 < ‖1-a‖ := by linarith only [l,r]
  refine ⟨norm_pos_iff.mp p,?_⟩
  have z := (mul_nonneg (norm_nonneg _) e).trans Z
  have B : ‖a‖*M ≤ 5*K*L := by
    linarith only [mul_le_mul_of_nonneg_right V e,mul_le_mul_of_nonneg_left Z o.le]
  have R : ‖a‖*‖p'‖ ≤ 5*K^2*L := by
    have J := N₁.trans (mul_le_mul_of_nonneg_left q o.le)
    linarith only [mul_le_mul_of_nonneg_left J (norm_nonneg a),
      mul_le_mul_of_nonneg_left B o.le]
  have G := norm_add_le (w-a*p') (b'*v)
  have F := norm_sub_le w (a*p')
  rw [norm_mul] at F G
  have X : ‖u+v‖+‖w-a*p'+b'*v‖ ≤ (1-‖a‖)*(M-ρ+100*K^2*L) := by
    linarith only [m,norm_add_le u v,G,F,R,T,B,
      mul_le_mul_of_nonneg_right D₁ (norm_nonneg v),
      mul_le_mul_of_nonneg_left T o.le,mul_nonneg (norm_nonneg a) t.le,
      mul_le_mul_of_nonneg_right l (mul_nonneg (sq_nonneg K) z),
      mul_le_mul_of_nonneg_left k (mul_nonneg o.le z),mul_nonneg o.le z]
  rw [norm_div,norm_div,add_assoc,← add_div,← le_sub_iff_add_le',div_le_iff₀ p]
  have u₀ : 0 ≤ M-ρ+100*K^2*L :=
    add_nonneg (sub_nonneg.mpr q) (by positivity)
  linarith only [X,mul_le_mul_of_nonneg_right r u₀]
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
