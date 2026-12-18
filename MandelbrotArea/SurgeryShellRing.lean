module

public import MandelbrotArea.SurgeryShellDisks
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Linear packing of disjoint disks on a common circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public theorem ring_pack (p : 0 < s) (q : 2*s ≤ d)
    (h : ∀ H ∈ I, ∃ x : ℂ, dist c x = d-s ∧ ball x (s/2) ⊆ H.val) :
    I.card * s ≤ 16*d := by
  choose! f b a using h
  let F := fun H ↦ ball (f H) (s/2)
  have j : (↑I : Set (↑components)).PairwiseDisjoint F := by
    intro H u G v w
    exact (components_disjoint H.property G.property (fun e ↦ w (Subtype.ext e))).mono
      (a H u) (a G v)
  have u : (⋃ H ∈ I, F H) ⊆ ball c d \ ball c (d-2*s) := by
    intro x t
    obtain ⟨H,w,l⟩ := mem_iUnion₂.mp t
    have y := mem_ball.mp l
    have e := b H w
    refine ⟨mem_ball.mpr ?_,fun g ↦ ?_⟩
    · linarith only [y,p,e,dist_triangle_right x c (f H)]
    linarith only [mem_ball.mp g,y,e,p,dist_triangle_left c (f H) x]
  have v := measureReal_mono (μ:=volume) u
    (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset j (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),measureReal_sdiff
    (ball_subset_ball (by linarith only [p])) measurableSet_ball measure_ball_lt_top.ne,
    ball_area _ (by linarith only [p,q]),ball_area _ (by linarith only [q])] at v
  rw [Finset.sum_eq_card_nsmul (fun H _ ↦ ball_area (f H) (show 0 ≤ s/2 by positivity)),
    nsmul_eq_mul] at v
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s*π by positivity)
  linarith only [v,show 0 ≤ s^2*π by positivity]

end Shell

end
end MandelbrotArea.Periods.Surgery
