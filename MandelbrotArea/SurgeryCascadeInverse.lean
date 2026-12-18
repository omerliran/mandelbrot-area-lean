module

public import MandelbrotArea.SurgeryCascadeFloor
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A uniform disk of injectivity for the remaining iterate at a derivative record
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


public lemma image_disk (a : 4*r*‖deriv ((quad c)^[m]) z‖ ≤ R)
    (h : Backward.Inverse c y z m R) : InjOn ((quad c)^[m]) (ball z r) := by
  obtain ⟨g,G,b⟩ := h
  have d := G.slope Charts.center_mem
  rw [b] at d
  have p := pos_of_mul_pos_left (G.pos.trans_eq d.symm) (norm_nonneg _)
  have S : ball z r ⊆ g '' disk := by
    apply Subset.trans _ (koebe_quarter G.ana G.inj)
    rw [b]
    apply ball_subset_ball
    apply le_of_mul_le_mul_left _ p
    rw [(state _ _ _).2.deriv] at a
    change 4*r*‖mulAt c z m‖ ≤ R at a
    linarith only [a,d]
  intro x u y t w
  obtain ⟨r,m,rfl⟩ := S u
  obtain ⟨s,l,rfl⟩ := S t
  rw [G.solves r m,G.solves s l] at w
  exact congrArg g (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr G.pos.ne') (add_left_cancel w))

public lemma shifted (p : 0 < d) (u : 0 < M) (w : ∀ i ≤ m, M ≤ ‖dyn c i‖)
    (t : ∀ i < m, d ≤ ‖critical i c‖^2)
    (e : ∀ i < m, d ≤ ‖(quad c)^[i] z‖^2) :
    Backward.Inverse c ((quad c)^[m] z) z m (d*M/1024) := by
  have l : 0 < d*M/1024 := by positivity
  have b : 514*(d*M/1024) < d*M := by linarith only [mul_pos p u]
  apply lift l (fun i j ↦ family l (wide l u b w t) i j.le)
  intro i j
  rw [show m-i=m-i-1+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow]
  exact b.trans_le (mul_le_mul (e _ (by omega)) (w i j.le) u.le (sq_nonneg _))

public theorem injective (s : c ∉ attracting) (a : 0 < A) (v : 0 < d)
    (h : Low c A (p+m)) (t : ∀ i < m, d ≤ ‖critical i c‖^2)
    (e : ∀ i < m, d ≤ ‖(quad c)^[i] (critical p c)‖^2) :
    InjOn ((quad c)^[m]) (ball (critical p c) (d*‖dyn c p‖/(4096*A))) := by
  have b := norm_pos_iff.mpr (no_short_of_out s (p+m)).nonzero
  apply image_disk _ (shifted v (div_pos b a)
    (fun i j ↦ (div_le_iff₀ a).mpr (by rw [mul_comm]; exact h i (by omega))) t e)
  rw [add_comm p,dyn_add,norm_mul]
  exact le_of_eq (by ring)

end Cascade

end
end MandelbrotArea.Periods.Surgery
