module

public import MandelbrotArea.RimReturnPlaneChainLinear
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
# Simultaneously controlling two independent monotone quantities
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

namespace Echo
open Gap.ContactsAtScale
variable {r₂ s₂ : ℝ}

namespace Chain
variable {F₁ : ℂ → ℂ} {Z₁₁ : ℕ → ℝ} {W₁₁ : ℕ → ℕ → ℝ}
/-- Join two monotone marks without any continuity assumption. -/
public lemma blend (s : InfiniteReturns c) (F : Failure c n i j θ R)
    (M : Monotone Z₁₁) (p : 0 < q) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ Failure c n a b θ ((4*(q:ℝ)-1)*R) ∧
      (q:ℝ)*(weights c (b-1)-weights c a) ≤ weights c n ∧
      (q:ℝ)*(Z₁₁ (b-1)-Z₁₁ a) ≤ Z₁₁ n-Z₁₁ 0 := by
  have h := F.strict
  have w := F.bound
  let L := Z₁₁ n-Z₁₁ 0
  have l : 0 ≤ L := sub_nonneg.mpr (M (Nat.zero_le n))
  let Y (i : ℕ) := L*weights c i + weights c n*(Z₁₁ i-Z₁₁ 0)
  have z := weights_pos c n
  have V : Monotone Y := by
    intro x y u
    exact add_le_add (mul_le_mul_of_nonneg_left (weights_mono _ u) l)
      (mul_le_mul_of_nonneg_left (sub_le_sub (M u) le_rfl) z.le)
  rcases l.eq_or_lt with d|d
  · obtain ⟨a,b,x,y,Q,H⟩ := short s F p
    have e := Q.strict
    have A : Z₁₁ (b-1)-Z₁₁ a ≤ 0 := by
      unfold L at d
      linarith only [d,M (Nat.zero_le a),M (show b-1 ≤ n by omega)]
    refine ⟨a,b,x,y,expand Q ?_,H.trans ((sub_le_self _ (weights_pos _ _).le).trans
      (weights_mono _ (by omega))),?_⟩
    · apply mul_le_mul_of_nonneg_right _ (positive F).le
      linarith only [Nat.cast_nonneg (α:=ℝ) q]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) A).trans l
  obtain ⟨a,b,x,y,Q,H⟩ := linear s F V (show 0 < 2*q by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at Q H
  rw [show (2:ℝ)*(2*q)=4*q by ring] at Q
  have e := Q.strict
  have g : Y (j-1) - Y i ≤ 2*L*weights c n := by
    have E : Z₁₁ (j-1) - Z₁₁ i ≤ L := sub_le_sub (M (by omega)) (M (Nat.zero_le _))
    unfold Y
    linarith only [mul_le_mul_of_nonneg_left E z.le,
      mul_le_mul_of_nonneg_left (weights_mono c (show j-1 ≤ n by omega)) d.le,
      mul_nonneg d.le (weights_pos c i).le]
  have v := H.trans g
  unfold Y at v
  refine ⟨a,b,x,y,Q,?_,?_⟩
  · apply le_of_mul_le_mul_left _ d
    have A := sub_nonneg.mpr (M (show a ≤ b-1 by omega))
    linarith only [v,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) z.le) A]
  apply le_of_mul_le_mul_left _ z
  have A := sub_nonneg.mpr (weights_mono c (show a ≤ b-1 by omega))
  change _ ≤ weights c n*L
  linarith only [v,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) d.le) A]
end Chain
end Echo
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
