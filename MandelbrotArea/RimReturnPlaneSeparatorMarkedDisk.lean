module

public import MandelbrotArea.RimReturnPlaneSeparatorLagRate
public import MandelbrotArea.RimReturnPlaneSeparatorSafe
public import MandelbrotArea.RimReturnGapNearWeighted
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

/-!
# A common local estimate for marked periodic points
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

/-- A single radius works at every periodic point marked with index m. -/
public lemma marked_disk (h : Sweep.NearlyNeutral.Marked c k L T κ₁ m y₀) (a : 0 < m) :
    Disk c y₀.2 y₀.1 L (1/(2*m)) 4 := by
  obtain ⟨σ,p,_,v,_,_,x,_,_,D,W⟩ := h
  have e : (0:ℝ) < m := by exact_mod_cast a
  have u : 1/(2*(m:ℝ)) ≤ σ/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [v]
  intro z Z
  apply D
  rw [mem_closedBall] at Z ⊢
  linarith only [dist_triangle z y₀.2 x,Z,W,mul_le_mul_of_nonneg_right u (sq_nonneg L),
    mul_nonneg p.le (sq_nonneg L)]

public lemma disk_slope (a : 0 < α) (v : α ≤ 1) (p : 0 < L)
    (D : Disk c z Q L α 4) (q : dist x z < α*L^2/2) :
    dist (mulAt c x Q) (mulAt c z Q) ≤ 80/α^2 * (dist x z/L^2) := by
  let f := fun u ↦ (quad c)^[Q] u - z
  have A : AnalyticOnNhd ℂ f (ball z (α*L^2)) := fun u _ ↦
    (iterate_entire c _ u (mem_univ _)).sub analyticAt_const
  have G : ∀ u ∈ ball z (α*L^2), ‖f u‖ ≤ 5*L^2 := by
    intro u U
    unfold f
    rw [← dist_eq_norm]
    linarith only [dist_triangle ((quad c)^[Q] u) u z,D _ (ball_subset_closedBall U),
      mem_ball.mp U,mul_le_mul_of_nonneg_right v (sq_nonneg L)]
  have F := scaled_slope (by positivity) A G (mem_ball.mpr q)
  have E (u : ℂ) : deriv f u = mulAt c u Q := by
    unfold f
    rw [deriv_sub_const,(state _ _ _).2.deriv]
    rfl
  rw [E,E] at F
  exact F.trans_eq (by field_simp;ring)

public lemma marked_turn (a : 0 < α) (v : α ≤ 1) (p : 0 < L)
    (D : Disk c z Q L α 4) (h : Cycle c z Q ε) (e : ε ≤ 1) :
    Turn c z Q ((α^2/80)*L^2) := by
  refine ⟨h.pos,h.returns,h.repels.le,?_⟩
  intro y Y
  have H : ∀ w ∈ ball z ((α^2/80)*L^2), ‖deriv ((quad c)^[Q]) w‖ ≤ 36 := by
    intro w b
    have R := mem_ball.mp b
    have V : dist w z < α*L^2/2 := by
      linarith only [R,mul_le_mul_of_nonneg_right
        (show α^2 ≤ α by nlinarith only [a,v]) (sq_nonneg L),show 0 < α*L^2 by positivity]
    have J : dist (mulAt c w Q) (mulAt c z Q) ≤ 1 := by
      apply (disk_slope a v p D V).trans
      calc
        _ ≤ 80/α^2 * ((α^2/80)*L^2/L^2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right R.le (sq_nonneg _))
            (by positivity)
        _ = 1 := by field_simp
    rw [dist_eq_norm] at J
    rw [(state c w Q).2.deriv]
    change ‖mulAt c w Q‖ ≤ 36
    linarith only [J,h.close,e,norm_sub_norm_le (mulAt c w Q) (mulAt c z Q)]
  have J := (convex_ball z _).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ (state c w Q).2.differentiableAt) H
      (mem_ball_self (by positivity)) (mem_ball.mpr Y)
  rwa [h.returns,← dist_eq_norm,← dist_eq_norm] at J

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
