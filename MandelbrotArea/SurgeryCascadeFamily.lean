module

public import MandelbrotArea.SurgeryCascadeMiddle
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
# A single inverse radius throughout a finite critical orbit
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


public theorem lift (p : 0 < R)
    (h : ∀ i < m, Backward.Inverse c (critical i c) c i R)
    (w : ∀ i < m, 514*R < dist ((quad c)^[m-i] z) c * ‖dyn c i‖) :
    Backward.Inverse c ((quad c)^[m] z) z m R := by
  have e : ∀ i ≤ m, Backward.Inverse c ((quad c)^[m] z) ((quad c)^[m-i] z) i R := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact Backward.trivial_inverse _ p
    | succ i ih =>
      intro t
      obtain ⟨g,G,b⟩ := ih (by omega)
      apply Backward.advance G
      · rw [b,show m-i=m-(i+1)+1 by omega,iterate_succ_apply']
      rintro ⟨v,l,j⟩
      obtain ⟨f,F,a⟩ := h i t
      have q := midpoint G F l (j.trans a.symm)
      rw [a,b] at q
      exact (w i t).not_ge q
  simpa only [Nat.sub_self,iterate_zero_apply] using e m le_rfl

@[expose] public def Wide (c : ℂ) (n : ℕ) (R : ℝ) :=
  ∀ i j, i+j < n → 514*R < ‖critical j c‖^2 * ‖dyn c i‖

public theorem family (p : 0 < R) (h : Wide c n R) :
    ∀ m ≤ n, Backward.Inverse c (critical m c) c m R := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t
    rw [critical_eq]
    apply lift p (fun i l ↦ ih i l (by omega))
    intro i l
    rw [show m-i=m-i-1+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
      add_sub_cancel_right,norm_pow,← critical_eq]
    exact h _ _ (by omega)

end Cascade

end
end MandelbrotArea.Periods.Surgery
