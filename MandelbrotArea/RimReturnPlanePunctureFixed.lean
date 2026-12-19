module

public import MandelbrotArea.RimReturnPlanePunctureBounded
public import MandelbrotArea.RimReturnPlanePunctureRepetition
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
# Local boundedness near a fixed point of an even entire map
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
public lemma finite_isolated (e : S.Finite) (x : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < 2*r → y ≠ x → y ∉ S := by
  obtain ⟨r,p,q⟩ := Metric.mem_nhdsWithin_iff.mp (Sweep.LimitPosts.away_of_finite e x)
  exact ⟨r/2,half_pos p,fun _ a b ↦ q ⟨mem_ball.mpr (by linarith only [a]),b⟩⟩

public lemma outside_fixed (g : AnalyticOnNhd ℂ f univ) (o : IsOpenMap f)
    (d : ∀ z, f (-z) = f z) (u : f 0 ≠ 0) (h : f x = x)
    (c : ((omission f)ᶜ).Finite) (m : x ∉ omission f) : x ∈ calm f := by
  let G (z : ℂ) := f (z-x)+x
  let S := (fun z : ℂ ↦ z-x) ⁻¹' (omission f)ᶜ
  have a : x+x ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (fun w ↦ u (w ▸ h))
  have j : S.Finite := c.preimage (show Injective (fun z : ℂ ↦ z-x)
    from fun _ _ p ↦ sub_left_inj.mp p).injOn
  have L : Sparse G S (x+x) := by
    refine ⟨fun z _ ↦ ((g _ (mem_univ _)).comp (analyticAt_id.sub analyticAt_const)).add
      analyticAt_const,a,?_,?_,?_,finite_isolated j⟩
    · change 0-x ∉ omission f
      intro v
      apply m
      simpa only [zero_sub,d,h] using omission_forward o v
    · change x+x-x ∉ omission f
      rwa [add_sub_cancel_right]
    intro z H k
    apply H
    change G z - x ∈ omission f
    rw [show G z - x = f (z-x) by unfold G; ring]
    exact omission_forward o k
  have J : G 0 = x+x := by simp [G,d,h]
  have V : G (x+x) = x+x := by simp [G,h]
  obtain ⟨r,B,p,Q⟩ := L.fixed_calm (J.trans_ne a) V
  have H (n : ℕ) (z : ℂ) : G^[n] (z+x) = f^[n] z + x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih]
      simp [G]
  refine ⟨r,B+‖x‖,p,?_⟩
  intro n y v
  have l := Q n (y+x) (by simpa [mem_ball] using v)
  rw [H] at l
  simpa using (norm_sub_le (f^[n] y+x) x).trans (add_le_add_left l _)

public lemma fixed_calm (g : AnalyticOnNhd ℂ f univ) (o : IsOpenMap f)
    (d : ∀ z, f (-z) = f z) (u : f 0 ≠ 0) (h : f x = x)
    (c : ((omission f)ᶜ).Finite) : x ∈ calm f := by
  by_cases m : x ∈ omission f
  · apply propagate g m
    intro r p
    exact ⟨x,mem_closedBall_self p.le,‖x‖,fun n ↦ by rw [IsFixedPt.iterate h n]⟩
  exact outside_fixed g o d u h c m

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
