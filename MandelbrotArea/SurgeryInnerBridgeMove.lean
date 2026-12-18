module

public import MandelbrotArea.SurgeryShiftBridgeCoverage
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Transport on the Koebe disk of a precritical inverse
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InnerBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

public lemma move (k : Backward.Inverse c y z n R)
    (h : 32*dist x z*‖deriv ((quad c)^[n]) z‖ < R) :
    dist ((quad c)^[n] x) ((quad c)^[n] z) ≤
      2*dist x z*‖deriv ((quad c)^[n]) z‖ ∧
    ‖deriv ((quad c)^[n]) x‖ ≤ 2*‖deriv ((quad c)^[n]) z‖ := by
  have P : 0 < ‖deriv ((quad c)^[n]) z‖ := by
    obtain ⟨g,G,b⟩ := k
    have t := G.slope Charts.center_mem
    rw [b] at t
    rw [(state _ _ _).2.deriv]
    exact pos_of_mul_pos_left (G.pos.trans_eq t.symm) (norm_nonneg _)
  let r := R/(4*‖deriv ((quad c)^[n]) z‖)
  have q : 4*r*‖deriv ((quad c)^[n]) z‖ ≤ R := by
    unfold r
    exact le_of_eq (by field_simp)
  have t : 8*dist x z < r :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith only [h])
  exact physical_growth ((iterate_entire c n).mono (subset_univ _)) (Cascade.image_disk q k) t

public lemma zero (k : Backward.Inverse c ((quad c)^[n] z) z n R)
    (h : 8*‖(quad c)^[n] z‖ < R) :
    ∃ y, (quad c)^[n] y = 0 ∧
      dist z y * ‖deriv ((quad c)^[n]) z‖ ≤ 2*‖(quad c)^[n] z‖ := by
  obtain ⟨g,G,b⟩ := k
  have p := G.pos
  let v := -((quad c)^[n] z)/(R:ℂ)
  have a : R*dist v 0 = ‖(quad c)^[n] z‖ := by
    unfold v
    rw [dist_zero_right,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_div_cancel₀ _ p.ne'
  have w : 8*dist v 0 < 1 := by
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [a,h]
  have e : v ∈ disk := mem_ball.mpr (by linarith only [w])
  refine ⟨g v,?_,?_⟩
  · rw [G.solves _ e]
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_neg_cancel]
  have d := (physical_growth G.ana G.inj w).1
  have u := G.slope Charts.center_mem
  rw [b] at d u
  rw [dist_comm,(state _ _ _).2.deriv]
  change dist (g v) z * ‖mulAt c z n‖ ≤ _
  linarith only [mul_le_mul_of_nonneg_right d (norm_nonneg (mulAt c z n)),
    congrArg (· * dist v 0) u,a]

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
