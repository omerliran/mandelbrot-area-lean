module

public import MandelbrotArea.RescalePropagate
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Uniform derivative control along a chain of clear disks
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contacts

public lemma inflate_base (a : 1 ≤ A) (i : ℕ) :
    inflate A i ≤ inflate A (i+1) := by
  rw [inflate]
  nlinarith only [inflate_one a i]

public lemma inflate_start (a : 1 ≤ A) (i : ℕ) : A ≤ inflate A i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (inflate_base a _)

public lemma Control.raise (t : Control f z R b A) (p : 0 < b) (u : A ≤ B) :
    Control f z R b B :=
  ⟨t.1.trans (mul_le_mul_of_nonneg_right u p.le),t.2.trans (mul_le_mul_of_nonneg_right u p.le)⟩

public lemma Floor.raise (t : Floor f z R b A) (p : 0 < b) (q : 0 < R) (u : A ≤ B) :
    Floor f z R b B := by
  unfold Floor at t ⊢
  exact t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u q.le)
      (norm_nonneg _)) (by positivity))

/-- A uniform bound for any two points which can be connected
through disks on which the derivative estimate holds. -/
public theorem connected (K : ℝ) (r : 0 < ε) (v : Real.exp 10 ≤ A) :
    ∃ B : ℝ, A ≤ B ∧ ∀ {f : ℂ → ℂ} {S : Set ℂ} {a x : ℂ} {b d : ℝ},
      AnalyticOnNhd ℂ f univ → 0 < b → 0 < d →
      (∀ z ∈ S, dist z a ≤ K*d) → Crossing S (step * (ε*d)) a x →
      Control f a (ε*d) b A →
      (∀ z ∈ S, ∀ y ∈ closedBall z (ε*d), Floor f y (ε*d) b A) →
      Control f x (ε*d) b B := by
  obtain ⟨m,t⟩ := capacity K (mul_pos step_pos r)
  have u := large_one v
  refine ⟨inflate A (2*m+1),inflate_start u _,?_⟩
  intro f S a x b d l p q z h y w
  rw [← mul_assoc] at h
  apply propagate (P:=fun i t ↦ Control f t (ε*d) b (inflate A i)) t q z h y
  · exact fun i _ G ↦ G.raise p (inflate_base u i)
  intro i g s j _ e F
  rw [inflate]
  exact extend l (mul_pos r q) p (v.trans (inflate_start u _)) F
    (fun _ k ↦ (w g s _ k).raise p (mul_pos r q) (inflate_start u _))
    (by rw [dist_comm,← mul_assoc];exact e)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
