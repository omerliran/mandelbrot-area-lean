module

public import MandelbrotArea.RimReturnPlaneSignedResponseChart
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
# A component or a disk excluding all centers through the last period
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

public theorem far (s : InfiniteReturns c) (D : Disk c n L P C)
    (g : L*‖velocity c n‖ ≤ 4) : L/8 ≤ proximity c n := by
  apply distance_lower
  intro a h i I z
  have R := mem_ball.mp h
  have V : dist a c ≤ L := by linarith only [R,D.radius]
  by_cases e : i < n
  · exact D.first a V i e z
  have E : i = n := by omega
  subst i
  have T := D.last a a V (by rw [dist_self];exact D.source.le)
  rw [← critical_eq,z,zero_sub] at T
  have Q := norm_sub_norm_le (-critical n c) (tangent c a n)
  rw [norm_neg,tangent,norm_mul,← dist_eq_norm a c,slope_eq s] at Q
  unfold tangent at T
  have J := norm_pos_iff.mpr (s.no_center n)
  have Y : dist a c*‖velocity c n‖ ≤ 1/2 := by
    linarith only [g,mul_le_mul_of_nonneg_right R.le (norm_nonneg (velocity c n))]
  linarith only [Q,T,J,mul_le_mul_of_nonneg_right Y J.le]

public theorem marked (s : InfiniteReturns c) (D : Disk c n L P C)
    (g : 4 ≤ L*‖velocity c n‖) :
    ∃ H : ↑components, period H = n+1 ∧ dist c (central H).val ≤ L/2 ∧
      Periods.score c H ≤ (6*C*‖dyn c (n+1)‖)^2 ∧
      Periods.score c H ≤ (3*‖critical n c‖^2/P)^2 := by
  have v : 0 < ‖velocity c n‖ := pos_of_mul_pos_right (by linarith only [g]) D.radius
  let R := 4/‖velocity c n‖
  have m : R ≤ L := (div_le_iff₀ v).mpr g
  have h : Tube c n R P := by
    refine ⟨by unfold R;positivity,D.source,norm_pos_iff.mpr (s.no_center n),?_,
      fun _ d ↦ D.first _ (d.trans m),fun _ _ d ↦ D.last _ _ (d.trans m)⟩
    rw [slope_eq s,← mul_assoc,show R*‖velocity c n‖ = 4 from div_mul_cancel₀ _ v.ne']
  obtain ⟨a,d,z⟩ := locate h
  have u : dist a c ≤ R := d.trans (half_le_self h.rad.le)
  obtain ⟨H,w,e,j⟩ := Return.component z (h.first a u)
  refine ⟨H,w,by rw [e,dist_comm];linarith only [d,m],?_⟩
  have A := (mul_le_mul_of_nonneg_left d (norm_nonneg (deriv (critical n) a))).trans
    (param_bound h d z)
  rw [Periods.score,j,e,dist_comm,centerDerivative,norm_mul,norm_mul,Complex.norm_two]
  constructor
  · apply pow_le_pow_left₀ (by positivity) _ 2
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
    have K := mul_le_mul (D.phase a (u.trans m)) A (by positivity)
      ((norm_nonneg _).trans (D.phase a (u.trans m)))
    linarith only [K]
  · apply pow_le_pow_left₀ (by positivity) _ 2
    rw [le_div_iff₀ h.thickness]
    have p := h.thickness
    have K := mul_le_mul (phase_bound h u) A (by positivity) (by positivity)
    linarith only [K]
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
