module

public import MandelbrotArea.RimReturnPlaneSeparatorPath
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
# From moving obstacles to traces in reciprocal coordinates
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

/-- In reciprocal coordinates centered at X, a collision of Y
with X produces a family of traces including infinity. -/
public lemma moving_traces (p : 0 < R) (u : 1 ≤ A)
    (o : AnalyticOnNhd ℂ f (ball c R)) (j : ∀ z ∈ ball c R, f z ≠ 0)
    (h : AnalyticOnNhd ℂ g (ball c R))
    (v : ∀ z ∈ ball c R, ‖g z/f z‖ ≤ A)
    (l₀ : a ∈ ball c R) (m : g a = f a) (w : ‖f c‖ ≤ A*dist (g c) (f c))
    (b : ∀ Z ∈ 𝒱, AnalyticOnNhd ℂ Z (ball c R) ∧
      ∀ z ∈ ball c R, f z ≠ Z z ∧ g z ≠ Z z ∧ ‖f z/(f z-Z z)‖ ≤ A)
    (n : ∀ Z ∈ 𝒱, ∀ W ∈ 𝒱, EqOn Z W (ball c R) ∨ ∀ z ∈ ball c R, Z z ≠ W z) :
    ∃ 𝒲, Traces c a R (A+1) (fun z ↦ g z/f z-1) 𝒲 ∧
      ∀ Z ∈ 𝒱, ∃ V ∈ 𝒲, (g c/f c-1)*V c*(f c-Z c) = g c-f c := by
  let φ := fun Z : ℂ → ℂ ↦ fun z ↦ f z/(f z-Z z)
  let V₀ : ℂ → ℂ := fun _ ↦ 0
  have D (Z) (k : Z ∈ 𝒱) (z) (l : z ∈ ball c R) : f z-Z z ≠ 0 :=
    sub_ne_zero.mpr ((b Z k).2 z l).1
  have i := j _ (mem_ball_self p)
  have I := norm_pos_iff.mpr i
  have U := one_pos.trans_le u
  refine ⟨insert V₀ (φ '' 𝒱),?_,?_⟩
  · refine ⟨by linarith only [u],p,fun z l ↦ ((h z l).div (o z l) (j z l)).sub
      analyticAt_const,?_,?_,?_,mem_insert _ _,?_,?_,?_,?_⟩
    · intro z l
      exact (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_left (v z l) _)
    · rw [show g c/f c-1 = (g c-f c)/f c by rw [sub_div,div_self i],norm_div,div_mul_eq_mul_div,le_div_iff₀ I]
      rw [dist_eq_norm] at w
      linarith only [w,norm_nonneg (g c-f c)]
    · rw [m,div_self (j a l₀),sub_self]
    · rintro V (rfl|⟨Z,k,rfl⟩)
      · exact analyticOnNhd_const
      intro z l
      exact (o z l).div ((o z l).sub ((b Z k).1 z l)) (D Z k z l)
    · rintro V (rfl|⟨Z,k,rfl⟩) z l
      · simp only [V₀,norm_zero]; positivity
      exact ((b Z k).2 z l).2.2.trans (le_add_of_nonneg_right one_pos.le)
    · rintro V (rfl|⟨Z,k,rfl⟩) z l
      · simp [V₀]
      have A₁ := D Z k z l
      have A₂ := j z l
      have E : 1+(g z/f z-1)*φ Z z = (g z-Z z)/(f z-Z z) := by
        unfold φ
        field_simp
        ring
      rw [E]
      exact div_ne_zero (sub_ne_zero.mpr ((b Z k).2 z l).2.1) A₁
    rintro V (rfl|⟨Z,k,rfl⟩) W (rfl|⟨Y,y,rfl⟩)
    · exact Or.inl (fun _ _ ↦ rfl)
    · exact Or.inr fun z l ↦ (div_ne_zero (j _ l) (D Y y z l)).symm
    · exact Or.inr fun z l ↦ div_ne_zero (j _ l) (D Z k z l)
    rcases n Z k Y y with J|J
    · exact Or.inl fun z l ↦ by simp only [φ,J l]
    refine Or.inr fun z l e ↦ J _ l ?_
    have X := (div_eq_div_iff (D Z k z l) (D Y y z l)).mp e
    exact (sub_right_inj.mp (mul_left_cancel₀ (j _ l) X)).symm
  intro Z k
  refine ⟨φ Z,mem_insert_of_mem _ (mem_image_of_mem _ k),?_⟩
  have X := D Z k c (mem_ball_self p)
  unfold φ
  field_simp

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
