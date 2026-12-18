module

public import MandelbrotArea.SurgeryYoungerFar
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
# Move the derivative comparison at a later record back through a large univalent disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


open Ramified.Landing.FullPull

public lemma shift (s : c ∉ attracting) (a : 0 ≤ A) (h : Low c A (p+m)) (l : i ≤ p)
    (v : ‖deriv ((quad c)^[m]) (critical i c)‖ ≤
      2*‖deriv ((quad c)^[m]) (critical p c)‖) :
    ‖dyn c p‖ ≤ 2*A*‖dyn c i‖ := by
  have b := h (m+i) (by omega)
  rw [add_comm p m,dyn_add,dyn_add,norm_mul,norm_mul] at b
  have t : deriv ((quad c)^[m]) (critical p c) ≠ 0 := by
    intro e
    exact (no_short_of_out s (m+p)).nonzero (by rw [dyn_add,e,zero_mul])
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr t)
  linarith only [b,mul_le_mul_of_nonneg_right v (mul_nonneg a (norm_nonneg (dyn c i)))]

public theorem scaled (s : c ∉ attracting) (a : 0 ≤ A) (o : 0 ≤ L)
    (h : Low c A (p+m)) (b : ‖dyn c p‖ ≤ B)
    (k : InjOn ((quad c)^[m]) (ball c ((9*L*B+1)*dist (critical p c) c))) :
    Gap.Local.Scaled c p (2*A) L := by
  intro i l v
  apply shift s a h l
  by_cases e : critical i c = critical p c
  · rw [e]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  let d := dist (critical p c) c
  have u : dist (critical i c) (critical p c) ≤ L*d*B :=
    v.trans (mul_le_mul_of_nonneg_left b (mul_nonneg o dist_nonneg))
  have w : 8*dist (critical i c) (critical p c) < 9*L*B*d := by
    linarith only [u,dist_pos.mpr e]
  have t : ball (critical p c) (9*L*B*d) ⊆ ball c ((9*L*B+1)*d) := by
    apply ball_subset_ball'
    unfold d
    linarith only
  exact (physical_growth (fun x _ ↦ iterate_entire c m x (mem_univ _)) (k.mono t) w).2

end Younger

end
end MandelbrotArea.Periods.Surgery
