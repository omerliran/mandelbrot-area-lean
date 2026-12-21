module

public import MandelbrotArea.RimReturnPlaneSignedResponseData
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
# Relative error and automatic smallness of every earlier velocity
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

public theorem normalized (Ω : Source c k ‖critical k c‖ R A B δ) (j : n ≤ k)
    (d : Data c k n L M θ) (q : 0 < θ) (h : 1024*A*constant A M*θ ≤ 1)
    (I : i ≤ n) (p : dist a c ≤ L) (w₀ : dist w a ≤ θ*‖critical k c‖^2) :
    ‖(quad a)^[i] w-critical i c-tangent c a i‖ ≤
      2*(constant A M*(θ*‖critical k c‖^2))*‖dyn c i‖ := by
  have v := norm_pos_iff.mpr (Ω.returns.no_center k)
  have H := bound Ω d q I
  have u : allowance c R L (θ*‖critical k c‖^2) i ≤ R/1024 := by
    apply H.trans
    apply le_of_mul_le_mul_left _ (one_pos.trans_le Ω.norm)
    linarith only [Ω.scale,mul_le_mul_of_nonneg_right h (sq_nonneg ‖critical k c‖)]
  have Z := error Ω (I.trans j) p (by positivity) w₀ (fun l y ↦ shifts d p l (y.trans I)) u
  exact Z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num))
    (norm_nonneg _))

public theorem relative (Ω : Source c k ‖critical k c‖ R A B δ) (j : n ≤ k)
    (d : Data c k n L M θ) (q : 0 < θ) (h : 1024*A*constant A M*θ ≤ 1)
    (b : 8*A*constant A M*θ ≤ ε)
    (I : i ≤ n) (p : dist a c ≤ L) (w₀ : dist w a ≤ θ*‖critical k c‖^2) :
    ‖(quad a)^[i] w-critical i c-tangent c a i‖ ≤ ε*‖critical i c‖ := by
  apply (normalized Ω j d q h I p w₀).trans
  have o := one_pos.trans_le Ω.norm
  have P : ‖critical k c‖^2*‖dyn c i‖ ≤ 4*A*‖critical i c‖ := by
    rw [← Ω.scale]
    linarith only [mul_le_mul_of_nonneg_left (Ω.clear.slope (I.trans j)) o.le]
  linarith only [mul_le_mul_of_nonneg_left P (mul_pos (const_pos A M) q).le,
    mul_le_mul_of_nonneg_right b (norm_nonneg (critical i c))]

/-- Every individual earlier velocity is small because it
contributes to a difference of two neighboring partial sums. -/
public theorem earlier (Ω : Source c k ‖critical k c‖ R A B δ) (j : n ≤ k)
    (d : Data c k n L M θ) (I : i < n) :
    (L*‖velocity c i‖)^2 ≤ 8*A*θ := by
  have m := Ω.returns
  have t := norm_pos_iff.mpr (m.no_center i)
  have H : L^2*(‖partialSum c (i+1)‖*‖velocity c i‖) ≤ 2*θ*‖critical k c‖^2 := by
    have G := norm_sub_le (joint c (i+1)) (joint c i)
    rw [joint_step,add_sub_cancel_left,norm_mul,← joint_step] at G
    linarith only [mul_le_mul_of_nonneg_left G (sq_nonneg L),
      d.signed i I.le,d.signed (i+1) I]
  have o := one_pos.trans_le Ω.norm
  have E := mul_le_mul_of_nonneg_left (Ω.clear.slope (I.le.trans j)) o.le
  rw [← mul_assoc,Ω.scale] at E
  have Y := mul_le_mul_of_nonneg_right E
    (show 0 ≤ L^2*(‖partialSum c (i+1)‖*‖velocity c i‖) by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos Ω.pos) t)
  have F := congrArg (fun z ↦ ‖critical k c‖^2*L^2*‖velocity c i‖*z) (reaction_product m i)
  linarith only [F,Y,mul_le_mul_of_nonneg_left H
    (show 0 ≤ A*‖critical i c‖ by positivity)]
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
