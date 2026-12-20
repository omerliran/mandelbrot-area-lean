module

public import MandelbrotArea.RimReturnPlaneSeparatorPrecede
public import MandelbrotArea.RimReturnPlaneSeparatorStart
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
# Uniform separation from preimages at all visits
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

/-- The old strong-visit lift and the short-period protection at a weak
visit give a single exclusion radius, including for the initial time. -/
public theorem protection (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ d : ℝ, 0 < d ∧
      ∀ {c : ℂ} {k i h : ℕ}, InfiniteReturns c → Shielded c k B → i ≤ k →
        ‖critical i c‖ ≤ T*‖critical k c‖ → 0 < h → i+h ≤ k →
        (∀ m, m < h → ‖critical m c‖ ≤ A*‖critical k c‖ → ‖dyn c (m+1)‖ < η ∨
          N*(m+1) ≥ h) →
        ∀ x, (quad c)^[h] x = 0 → d*‖critical k c‖ ≤ dist x (critical i c) := by
  obtain ⟨A,η,a,y,H⟩ := common_time b t
  obtain ⟨C,o,F⟩ := FlightWindow.source b
  refine ⟨A,η,a,y,?_⟩
  intro N N₀
  obtain ⟨d,θ,p,q,G⟩ := H N
  let ρ := (1/16)*θ/(16*T*C)
  have r : 0 < ρ := by unfold ρ;positivity
  refine ⟨min d ρ,lt_min p r,?_⟩
  intro c k i h s V I U v W J x X
  have g := norm_pos_iff.mpr (s.no_center k)
  rcases le_total ‖dyn c (i+1)‖ θ with e|e
  · obtain ⟨_,L,Y,Z⟩ := G s V I U e
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) g.le)
    apply Z h v _ x X
    let m := first_strong c k A η
    by_cases l : m < h
    · exact (J _ l L).resolve_left Y.not_gt
    exact (le_of_not_gt l).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ N₀))
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) g.le)
  by_contra! P
  rw [← div_lt_iff₀ g] at P
  have Ω := F s V (norm_nonneg _)
  obtain ⟨z,m,o₀⟩ := lift_point t Ω.norm (by norm_num : 0 < (1:ℝ)/16)
    (by norm_num) Ω I e (by rwa [Moment.point,norm_div,div_le_iff₀ g]) P.le
  have p₀ := Ω.clear.pos
  apply Ω.clear.avoids (h+i) (by omega) z (ball_subset_ball (by linarith only [p₀]) m)
  rw [iterate_add_apply,o₀,X]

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
