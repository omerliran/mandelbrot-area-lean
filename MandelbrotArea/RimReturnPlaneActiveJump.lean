module

public import MandelbrotArea.RimReturnPlaneActiveRun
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
# A large change of input across a small starting point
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

/-- Leaving the small region in one jump also costs only the
variation times the current budget. -/
public theorem jump (k : 1 ≤ K) (t : 0 < ρ) (D : Panel Ψ X₅ G₅ K ρ n)
    (h : Path X₅ G₅ Z₅ ρ) (I : i < n)
    (Q : Along Ψ X₅ Z₅ ρ M n i) (p : 100000*K*M ≤ 1)
    (a : ‖X₅ i‖ ≤ ρ) (b : M ≤ ‖X₅ (i+1)-X₅ i‖) :
    Along Ψ X₅ Z₅ ρ (M+16*K*M*‖X₅ (i+1)-X₅ i‖) n (i+1) := by
  have e := actual D I.le Q
  have v : ρ ≤ M := by linarith only [e,norm_nonneg (Z₅ i-X₅ i)]
  have m := t.trans_le v
  have o := one_pos.trans_le k
  have y : ‖Z₅ i‖ ≤ M := by linarith only [a,e,norm_sub_norm_le (Z₅ i) (X₅ i)]
  have g : ‖G₅ i*(Z₅ i)^2‖ ≤ K*M^2 := by
    rw [norm_mul,norm_pow];gcongr; exact D.coeff _ I
  let d := ‖X₅ (i+1)-X₅ i‖
  have w : ρ+‖Z₅ (i+1)-X₅ (i+1)‖ ≤ M+K*M^2 := by
    rw [h.step,show ∀ x y z v : ℂ, x+y+(z-v)-z=x-v+y by intros;ring]
    linarith only [g,e,norm_add_le (Z₅ i-X₅ i) (G₅ i*(Z₅ i)^2)]
  have j : ‖Z₅ (i+1)‖ ≤ 3*d := by
    have q : ‖X₅ (i+1)‖ ≤ d+‖X₅ i‖ := by
      unfold d;linarith only [norm_sub_norm_le (X₅ (i+1)) (X₅ i)]
    have u : M ≤ d := b
    linarith only [w,q,a,u,norm_sub_norm_le (Z₅ (i+1)) (X₅ (i+1)),
      mul_le_mul_of_nonneg_right p m.le,m]
  have l : d ≤ 2*K := by
    unfold d;linarith only [D.bound i I.le,D.bound (i+1) I,norm_sub_le (X₅ (i+1)) (X₅ i)]
  intro r i₁ i₂ i₃
  have c := D.error k i₁ i₂ i₃ (z:=Z₅ (i+1)) (by linarith only [l,j,k])
  have u : ρ*‖Z₅ (i+1)‖ ≤ K*M*(3*d) :=
    mul_le_mul (v.trans (le_mul_of_one_le_left m.le k)) j (norm_nonneg _) (by positivity)
  have r₁ : M ≤ d := b
  have y₁ := mul_le_mul_of_nonneg_left r₁ (mul_pos o m).le
  change ρ+_ ≤ M+16*K*M*d
  linarith only [u,y₁,c,w,norm_sub_le_norm_sub_add_norm_sub
    (Ψ (i+1) r (Z₅ (i+1))) (Z₅ (i+1)) (X₅ (i+1)),mul_pos o (sq_pos_of_pos m)]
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
