module

public import MandelbrotArea.RimReturnPlaneChainWindow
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
# Simultaneous short time and small weight at a fixed start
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
public theorem simultaneous (s : InfiniteReturns c) (F : Failure c n i j θ R) :
    ∃ k, i ≤ k ∧ k < j ∧ Blocked c n k (5*R/2) ∧
      (∀ t : ℕ, k < t → t ≤ n → ∀ r : ℝ, 0 ≤ r →
        InjOn ((quad c)^[t-k]) (ball (critical k c) (r*‖dyn c k‖)) →
          r*((t-k:ℕ):ℝ) < 5*R*n) ∧
      ∀ q : ℝ, 1 ≤ q →
      ∃ t : ℕ, k < t ∧ t ≤ j ∧
        Failure c n k t θ (5*q*R) ∧
        q*(weights c (t-1)-weights c k) ≤ weights c n ∧
        q*((t-1-k:ℕ):ℝ) ≤ n := by
  let W := weights c n
  let Y (u : ℕ) := (n:ℝ)*weights c u + u*W
  have a := F.strict
  have d := F.bound
  have x : 0 < n := by omega
  have x₀ : 0 < (n:ℝ) := by positivity
  have y : 0 < W := weights_pos c n
  have m : Monotone Y :=
    fun _ _ h ↦ add_le_add (mul_le_mul_of_nonneg_left (weights_mono c h) x₀.le)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) y.le)
  have p := mul_pos x₀ y
  have h : 0 ≤ Y i := add_nonneg (mul_nonneg x₀.le (weights_pos c i).le) (by positivity)
  have v (l) (e : l ≤ n) : 2*Y l+n*W ≤ 5*(n*W) := by
    have T := m e
    change _ ≤ (n:ℝ)*W + n*W at T
    linarith only [T]
  obtain ⟨k,u,w,G,Z⟩ := select s F m p h v
  refine ⟨k,u,w,⟨w.trans_le d,by have a₁ := positive F; positivity,?_⟩,?_,?_⟩
  · intro t b e r y₁ I
    have L := G t b e r y₁ I
    have D : 0 ≤ (t:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr b.le)
    unfold Y W at L
    apply lt_of_mul_lt_mul_left _ x₀.le
    unfold W at y
    linarith only [L,mul_nonneg (mul_nonneg y₁ y.le) D]
  · intro t b e r y₁ I
    have L := G t b e r y₁ I
    have D := sub_nonneg.mpr (weights_mono c b.le)
    rw [Nat.cast_sub b.le]
    unfold Y at L
    apply lt_of_mul_lt_mul_right _ y.le
    linarith only [L,mul_nonneg (mul_nonneg y₁ x₀.le) D]
  intro q b
  obtain ⟨t,o,g,J,E⟩ := Z q b
  rw [show q*(R*(5*(n*W))/(n*W))=5*q*R by field_simp] at J
  have A : k ≤ t-1 := by omega
  have z := one_pos.trans_le b
  have T := sub_nonneg.mpr (weights_mono c A)
  have D : 0 ≤ ((t-1:ℕ):ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr A)
  unfold Y at E
  refine ⟨t,o,g,J,?_,?_⟩
  · apply le_of_mul_le_mul_left _ x₀
    change _ ≤ (n:ℝ)*W
    linarith only [E,mul_nonneg (mul_nonneg z.le y.le) D]
  rw [Nat.cast_sub A]
  apply le_of_mul_le_mul_right _ y
  linarith only [E,mul_nonneg (mul_nonneg x₀.le z.le) T]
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
