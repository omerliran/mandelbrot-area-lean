module

public import MandelbrotArea.SurgeryCascadeOverlap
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
# A symmetric bound for two inverse disks meeting at one base point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


public lemma half (G : Pullback c y n R g) (e : ‖v‖ ≤ 1/2) :
    dist (g v) (g 0) ≤ 2 * ‖deriv g 0‖ ∧
    ‖mulAt c (g 0) n‖ ≤ 16*‖mulAt c (g v) n‖ ∧
    ‖mulAt c (g v) n‖ ≤ 16*‖mulAt c (g 0) n‖ := by
  have p : 1/2 ≤ 1-‖v‖ := by linarith only [e]
  have b : ‖v‖ < 1 := by linarith only [e]
  obtain ⟨l,u⟩ := Gap.pull_carry G (mem_ball_zero_iff.mpr b)
  refine ⟨?_,?_,?_⟩
  · rw [dist_eq_norm]
    apply (Univalent.growth G.ana G.inj b).trans
    rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr b))]
    linarith only [mul_le_mul_of_nonneg_left e (norm_nonneg (deriv g 0)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p 2) (norm_nonneg (deriv g 0))]
  · linarith only [u,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) p 3)
      (norm_nonneg (mulAt c (g 0) n))]
  linarith only [l,mul_le_mul_of_nonneg_right p (norm_nonneg (mulAt c (g v) n))]

public theorem midpoint (G : Pullback c y n R g) (F : Pullback c z n R f)
    (l : v ∈ disk) (h : g v = f 0) :
    dist (g 0) (f 0) * ‖mulAt c (f 0) n‖ ≤ 514*R := by
  have x : ‖v/2‖ ≤ 1/2 := by
    rw [norm_div,Complex.norm_two]
    exact div_le_div_of_nonneg_right (mem_ball_zero_iff.mp l).le (by norm_num)
  have y : ‖v/2-v‖ ≤ 1/2 := by
    rwa [show v/2-v = -(v/2) by ring,norm_neg]
  have z := overlap G F l h (mem_ball_zero_iff.mpr (by linarith only [x] : ‖v/2‖ < 1))
    (mem_ball_zero_iff.mpr (by linarith only [y]))
  obtain ⟨a,_,b⟩ := half G x
  obtain ⟨d,e,_⟩ := half F y
  rw [← z] at d e
  have t : ‖mulAt c (f 0) n‖ ≤ 256*‖mulAt c (g 0) n‖ := by linarith only [e,b]
  have r : dist (g 0) (f 0) ≤ 2*‖deriv g 0‖+2*‖deriv f 0‖ :=
    (dist_triangle_left _ _ (g (v/2))).trans (add_le_add a d)
  linarith only [mul_le_mul_of_nonneg_right r (norm_nonneg (mulAt c (f 0) n)),
    mul_le_mul_of_nonneg_right t (norm_nonneg (deriv g 0)),
    G.slope Charts.center_mem,F.slope Charts.center_mem]

end Cascade

end
end MandelbrotArea.Periods.Surgery
