module

public import MandelbrotArea.RimReturnPlaneSwitchHigh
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
# From the homogeneous coordinates into the unperturbed phase chart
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

public lemma phase_coordinate (k : 1 ≤ K) (t : 0 < ρ)
    (D : Bounds X₅ G₅ K ρ n) (I : i ≤ n)
    (Q : Fits X₅ G₅ Z₅ ρ L i) (q : L ≤ M) (m : 100000*K*M ≤ 1)
    (x : ‖X₅ i‖ ≤ 4*M) :
    ‖Z₅ i‖ ≤ 10*M ∧ ρ+‖Z₅ i-X₅ i‖ ≤ L+10*K*M^2 := by
  obtain ⟨u,w,h,j⟩ := Q.witness
  have o := one_pos.trans_le k
  have e : 0 ≤ M := by linarith only [q,j,t,norm_nonneg u,norm_nonneg w]
  have d := D.phase i I
  have p := adjust_bound t D I
  have f : 4*K*M ≤ 1 := by linarith only [m,mul_nonneg o.le e]
  have z : ‖Z₅ i‖ ≤ 10*M :=
    (control k t (j.trans q) f d p (D.size i I) h).1.trans (by linarith only [x])
  refine ⟨z,?_⟩
  let b := drift G₅ i
  let a := adjust X₅ G₅ ρ i
  have v : Z₅ i-X₅ i = u-(w-b*u-a)*Z₅ i := by
    unfold b a
    unfold Represents at h
    linear_combination h
  have g := mul_le_mul (multiplier k (j.trans q) d p) z (norm_nonneg _) (by positivity)
  rw [v]
  have r := norm_sub_le u ((w-b*u-a)*Z₅ i)
  rw [norm_mul] at r
  unfold b a at r ⊢
  linarith only [r,g,j,norm_nonneg w]

public theorem into (k : 1 ≤ K) (t : 0 < ρ)
    (D : Bounds X₅ G₅ K ρ n) (Y : Atlas G₅ Φ K n) (I : i ≤ n)
    (Q : Fits X₅ G₅ Z₅ ρ L i) (q : L ≤ M) (m : 100000*K*M ≤ 1)
    (x : ‖X₅ i‖ ≤ 4*M) :
    Near Φ X₅ Z₅ ρ (L+110*K*M^2) i := by
  obtain ⟨z,a⟩ := phase_coordinate k t D I Q q m x
  have o := one_pos.trans_le k
  have r : K*(‖(0:ℂ)‖+‖Z₅ i‖) ≤ 1 := by
    rw [norm_zero,zero_add]
    linarith only [m,mul_le_mul_of_nonneg_left z o.le,mul_nonneg o.le (norm_nonneg (Z₅ i))]
  obtain ⟨y,h,b⟩ := Y.move i I 0 (Z₅ i) r
  rw [Y.zero i I,zero_add] at h
  rw [sub_zero,norm_zero,zero_add] at b
  refine ⟨y,h,?_⟩
  have g := norm_sub_le_norm_sub_add_norm_sub y (Z₅ i) (X₅ i)
  linarith only [a,g,b,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) z 2) o.le]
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
