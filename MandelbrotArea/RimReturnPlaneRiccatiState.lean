module

public import MandelbrotArea.RimReturnPlaneRiccatiAlgebra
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
# Recovering a small error from the two coordinates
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

public lemma multiplier (k : 1 ≤ K) (m : ρ+‖u‖+‖w‖ ≤ M)
    (D : ‖b‖ ≤ K) (N : ‖p‖ ≤ K*ρ) :
    ‖w-b*u-p‖ ≤ K*M := by
  have H := norm_sub_le (w-b*u) p
  have T := norm_sub_le w (b*u)
  rw [norm_mul] at T
  linarith only [H,T,N,mul_le_mul_of_nonneg_left m (zero_le_one.trans k),
    mul_le_mul_of_nonneg_right D (norm_nonneg u),
    mul_le_mul_of_nonneg_right k (norm_nonneg w)]

public lemma small (k : 1 ≤ K) (t : 0 < ρ) (m : ρ+‖u‖+‖w‖ ≤ M)
    (P : 4*K*M ≤ 1) : ρ ≤ M ∧ ‖u‖ ≤ M ∧ M ≤ 1 := by
  have q : ρ ≤ M := by linarith only [m,norm_nonneg u,norm_nonneg w]
  exact ⟨q,by linarith only [m,t,norm_nonneg w],by
    linarith only [P,le_mul_of_one_le_left (t.le.trans q) k]⟩

public theorem control (k : 1 ≤ K) (t : 0 < ρ) (m : ρ+‖u‖+‖w‖ ≤ M)
    (P : 4*K*M ≤ 1) (D : ‖b‖ ≤ K) (N : ‖p‖ ≤ K*ρ)
    (X : ‖x‖ ≤ K) (h : Represents b p x z u w) :
    ‖z‖ ≤ 2*(‖x‖+M) ∧ ‖x+u‖ ≤ 2*K ∧ ‖z-x‖ ≤ 5*K^2*M := by
  obtain ⟨q,v,l⟩ := small k t m P
  have Y := multiplier k m D N
  have A : 1/2 ≤ ‖1+w-b*u-p‖ := by
    have b₀ := norm_sub_norm_le (1:ℂ) (-(w-b*u-p))
    rw [norm_one,norm_neg,sub_neg_eq_add,show 1+(w-b*u-p) = 1+w-b*u-p by ring] at b₀
    linarith only [P,Y,b₀]
  have T := congrArg norm h
  rw [norm_mul] at T
  have Z : ‖z‖ ≤ 2*(‖x‖+M) := by
    linarith only [T,mul_le_mul_of_nonneg_right A (norm_nonneg z),norm_add_le x u,v]
  refine ⟨Z,by linarith only [norm_add_le x u,X,k,v,l],?_⟩
  have H : z-x = u-(w-b*u-p)*z := by
    unfold Represents at h
    linear_combination h
  have Y₁ := mul_le_mul Y (show ‖z‖ ≤ 4*K by linarith only [Z,X,l,k]) (norm_nonneg _)
    ((norm_nonneg _).trans Y)
  rw [H]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have j : 1 ≤ K^2 := one_le_pow₀ k
  linarith only [v,Y₁,le_mul_of_one_le_left (t.le.trans q) j]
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
