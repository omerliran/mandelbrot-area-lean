module

public import MandelbrotArea.RimReturnPlaneActivePropagate
public import MandelbrotArea.RimReturnPlaneActiveJump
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
# Converting between local phase coordinates and future projections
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

public lemma along_mono (Q : Along Ψ X₅ Z₅ ρ M n i) (q : M ≤ L) :
    Along Ψ X₅ Z₅ ρ L n i := fun j a b e ↦ (Q j a b e).trans q

public theorem enter (k : 1 ≤ K) (t : 0 < ρ) (D : Panel Ψ X₅ G₅ K ρ n)
    (Y : Atlas G₅ Φ K n) (I : i ≤ n) (Q : Along Ψ X₅ Z₅ ρ L n i)
    (q : L ≤ M) (m : 100000*K*M ≤ 1) (x : ‖X₅ i‖ ≤ 4*M) :
    Near Φ X₅ Z₅ ρ (L+110*K*M^2) i := by
  have a := actual D I Q
  have h : ‖Z₅ i‖ ≤ 5*M := by
    linarith only [t,x,q,a,norm_sub_norm_le (Z₅ i) (X₅ i)]
  have o := one_pos.trans_le k
  have r : K*(‖(0:ℂ)‖+‖Z₅ i‖) ≤ 1 := by
    rw [norm_zero,zero_add]
    linarith only [m,mul_le_mul_of_nonneg_left h o.le,mul_nonneg o.le (norm_nonneg (Z₅ i))]
  obtain ⟨y,H,b⟩ := Y.move i I 0 (Z₅ i) r
  rw [Y.zero i I,zero_add] at H
  rw [sub_zero,norm_zero,zero_add] at b
  refine ⟨y,H,?_⟩
  have g := norm_sub_le_norm_sub_add_norm_sub y (Z₅ i) (X₅ i)
  linarith only [a,g,b,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h 2) o.le,mul_nonneg o.le (sq_nonneg M)]

public theorem leave (k : 1 ≤ K) (t : 0 < ρ) (D : Panel Ψ X₅ G₅ K ρ n)
    (Y : Atlas G₅ Φ K n) (I : i ≤ n) (Q : Near Φ X₅ Z₅ ρ L i)
    (m : 100000*K*M ≤ 1) (v : L ≤ 2*M) (x : ‖X₅ i‖ ≤ 4*M) :
    Along Ψ X₅ Z₅ ρ (L+236*K*M^2) n i := by
  obtain ⟨y,a,b⟩ := Q.witness
  have r : ρ ≤ 2*M := by linarith only [b,v,norm_nonneg (y-X₅ i)]
  have p : 0 < M := by linarith only [r,t]
  have o := one_pos.trans_le k
  have h : ‖y‖ ≤ 6*M := by linarith only [b,t,v,x,norm_sub_norm_le y (X₅ i)]
  have c := Y.close i I y (by linarith only [m,mul_le_mul_of_nonneg_left h o.le,mul_pos o p])
  rw [a] at c
  have d : ‖Z₅ i-y‖ ≤ 36*K*M^2 := c.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) o.le).trans_eq (by ring))
  have z : ‖Z₅ i‖ ≤ 7*M := by
    linarith only [norm_sub_norm_le (Z₅ i) y,d,h,mul_le_mul_of_nonneg_right m p.le,p]
  intro j u J R
  have A := D.error k u J R (z:=Z₅ i)
    (by linarith only [k,z,m,le_mul_of_one_le_left p.le k])
  have B : ρ*‖Z₅ i‖ ≤ 2*M*(7*M) :=
    mul_le_mul r z (norm_nonneg _) (by positivity)
  linarith only [b,d,A,B,norm_sub_le_norm_sub_add_norm_sub
    (Ψ i j (Z₅ i)) (Z₅ i) (X₅ i),norm_sub_le_norm_sub_add_norm_sub (Z₅ i) y (X₅ i),
    le_mul_of_one_le_left (sq_nonneg M) k,sq_nonneg M]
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
