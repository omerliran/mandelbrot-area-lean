module

public import MandelbrotArea.RimReturnPlaneEchoTest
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
# A fixed additive loss of inverse radius under an injective map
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
public lemma scalar (p : 2 < A) (h : 0 ≤ X) :
    (A-2) * (X/(1-A⁻¹)^2) ≤ A*X := by
  have t : 0 < A := by linarith only [p]
  have e : 0 < 1-A⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith only [p]))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  field_simp
  linarith only [h]

/-- Koebe growth loses at most two units of inverse radius. -/
public lemma growth (p : 2 < A) (a : AnalyticOnNhd ℂ F₁ (ball x R))
    (u : InjOn F₁ (ball x R)) (b : A * dist z x < R) :
    (A-2) * dist (F₁ z) (F₁ x) ≤ A * (dist z x * ‖deriv F₁ x‖) := by
  by_cases k : z = x
  · simp only [k,dist_self,mul_zero,zero_mul,le_refl]
  have t : 0 < A := by linarith only [p]
  let α₁ := (A:ℂ)*(z-x)
  let g (w : ℂ) := x+α₁*w
  have d : α₁ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr t.ne') (sub_ne_zero.mpr k)
  have H : ‖α₁‖ = A*dist z x := by
    unfold α₁
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg t.le,dist_eq_norm]
  have l : MapsTo g (ball 0 1) (ball x R) := by
    intro w h
    change x+α₁*w ∈ ball _ _
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp h).le).trans_lt
      (H.trans_lt b)
  have v : AnalyticOnNhd ℂ (F₁ ∘ g) (ball 0 1) :=
    fun y h ↦ (a _ (l h)).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have i : InjOn (F₁ ∘ g) (ball 0 1) :=
    u.comp (fun _ _ _ _ e ↦ mul_left_cancel₀ d (add_left_cancel e)) l
  let w := (A:ℂ)⁻¹
  have y : ‖w‖ = A⁻¹ := by
    unfold w
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg t.le]
  have c : g w = z := by
    unfold g w α₁
    have n := Complex.ofReal_ne_zero.mpr t.ne'
    field_simp
    ring
  have r : g 0 = x := by simp [g]
  have m : HasDerivAt g α₁ 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul α₁).const_add x
  have t₁ : ‖w‖ < 1 := by rw [y];exact inv_lt_one_of_one_lt₀ (by linarith only [p])
  have q := Univalent.growth v i t₁
  rw [comp_apply,comp_apply,c,r,← dist_eq_norm,y,
    ((a _ (l (mem_ball_self one_pos))).differentiableAt.hasDerivAt.comp 0 m).deriv,
    norm_mul,r,H,show ‖deriv F₁ x‖*(A*dist z x)*A⁻¹ = dist z x*‖deriv F₁ x‖ by
      field_simp] at q
  exact (mul_le_mul_of_nonneg_left q (by linarith only [p] : 0 ≤ A-2)).trans
    (scalar p (by positivity))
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
