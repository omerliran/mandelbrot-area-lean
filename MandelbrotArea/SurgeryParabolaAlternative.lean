module

public import MandelbrotArea.SurgeryParabolaPrice
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Either a large interior disk toward the prescribed parameter or a strictly closer center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Parabola

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
open Cone

variable {H G : ↑components} {T D d α β u : ℝ}


public theorem alternative (s : c ∉ attracting) (H : ↑components) (p : 0 < T) :
    (∃ x : ℂ, dist x (central H).val = T ∧ dist c x = dist c (central H).val - T ∧
      ball x (127*T/128) ⊆ H.val) ∨ ∃ G : ↑components, Step c H G T := by
  obtain ⟨z,u,e⟩ := Cone.direction s H
  let d := dist c (central H).val
  have q : 0 < d := center_dist_pos s H
  have v := min_le_right d T
  by_cases h : Cone.insideRadius H z (min d T) ≤ min d T - (min d T)^2/(128*T)
  · right
    obtain ⟨t,l,b⟩ := cross u (lt_min q p).le v h
    apply progress b s
    simpa only [d,e] using Cone.distance H u (l.trans (min_le_left _ _))
  left
  have w : T < d := by
    by_contra! b
    rw [min_eq_left b,Cone.insideRadius,show along H z d = c from e,
      infDist_zero_of_mem (show c ∈ H.valᶜ from outside_component s H)] at h
    apply h
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left b q.le,sq_pos_of_pos q]
  rw [min_eq_right w.le] at h
  have k : 127*T/128 ≤ Cone.insideRadius H z T := by
    have r : T^2/(128*T) = T/128 := by field_simp
    rw [r] at h
    linarith only [h]
  refine ⟨along H z T,?_,?_,(ball_subset_ball k).trans ball_infDist_compl_subset⟩
  · simpa only [Cone.start,sub_zero] using Cone.distance H u p.le
  simpa only [d,e] using Cone.distance H u w.le

public theorem area_or_step (s : c ∉ attracting) (H : ↑components) (p : 0 < T) :
    T^2 * π ≤ 2 * volume.real H.val ∨ ∃ G : ↑components, Step c H G T := by
  rcases alternative s H p with ⟨x,_,_,y⟩|h
  · left
    linarith only [NeutralCycle.area_disk (by positivity) y,mul_nonneg (sq_nonneg T) Real.pi_pos.le]
  exact Or.inr h

end Parabola

end
end MandelbrotArea.Periods.Surgery
