module

public import MandelbrotArea.SurgerySingleDeepFree
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Moving a nearly vanishing orbit to an actual zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


public lemma Free.zero (a₀ : Free c x i (16*r)) (p : 0 < r)
    (z : (quad c)^[i] x = y) (b : ‖y‖ < r) :
    ∃ u, (quad c)^[i] u = 0 ∧ r * dist u x ≤ ‖y‖ * dist x c := by
  obtain ⟨g,l,o⟩ := a₀.inverse (by positivity)
  have k : c ∉ g '' disk :=
    a₀ i le_rfl g l (by rwa [Nat.sub_self,iterate_zero_apply])
  have j : ‖deriv g 0‖ ≤ 4*dist x c := by
    by_contra! t
    apply k
    apply koebe_quarter l.ana l.inj
    rw [mem_ball,o,dist_comm]
    linarith only [t]
  let v := -y/((16*r:ℝ):ℂ)
  have f : 8*dist v 0 < 1 := by
    unfold v
    rw [dist_zero_right,norm_div,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [p,b]
  have e : v ∈ disk := mem_ball.mpr (by linarith only [f])
  refine ⟨g v,?_,?_⟩
  · rw [l.solves v e,z]
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity)),add_neg_cancel]
  have d := (physical_growth l.ana l.inj f).1
  rw [o] at d
  have l : 16*r*dist v 0 = ‖y‖ := by
    unfold v
    rw [dist_zero_right,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_div_cancel₀ _ (by positivity)
  apply (mul_le_mul_of_nonneg_left d p.le).trans
  linarith only [mul_le_mul_of_nonneg_left j
    (show 0 ≤ 2*r*dist v 0 by positivity),congrArg (· * dist x c) l,
    mul_nonneg (norm_nonneg y) (dist_nonneg (x:=x) (y:=c))]

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
