module

public import MandelbrotArea.RamifiedRatioDrop
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Controlling earlier critical values without full clearance
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

variable {m : ℕ}

/-- Factor needed to dominate every earlier branch by the prescribed amount. -/
@[expose] public def ratioCost (B : ℝ) := 2*(toll 2+1)*B/Marked.windowRadius 1

public lemma ratioCost_pos (t : 0 < B) : 0 < ratioCost B := by
  have := Marked.window_pos (R := 1) one_pos
  have := one_pos.trans_le (toll_one 2)
  unfold ratioCost
  positivity

public theorem partial_drop (h : Marked.Based a R q f) (k : clear a R m)
    (d : 64*dist x a ≤ Marked.windowRadius R) (b : ratioCost B * dist x a < R)
    (e : Preimages.Earlier x m y) :
    B * dist x (f x) ≤ dist y x := by
  obtain ⟨i,w,u⟩ := e
  have v : x ∈ ball a (Marked.windowRadius R/2) := mem_ball.mpr
    (by linarith only [d,Marked.window_pos h.pos])
  have z := Marked.window_sub h.pos (ball_subset_ball
    (half_le_self (Marked.window_pos h.pos).le) v)
  obtain ⟨g,o,r⟩ := Punctures.extend k z w.le u
  have l (t) (s : t ∈ ball a R) : g t ≠ t := fun l ↦ k _ s i w (Marked.first_hit o s l).hit
  have t := ratio_schwarz h o l v
  have p := Marked.window_pos (R := 1) one_pos
  rw [ratioCost,div_mul_eq_mul_div,div_lt_iff₀' p,← window_factor] at b
  rw [r] at t
  rcases le_or_gt B 0 with j|j
  · exact (mul_nonpos_of_nonpos_of_nonneg j dist_nonneg).trans dist_nonneg
  apply le_of_mul_le_mul_left _ (Marked.window_pos h.pos)
  linarith only [mul_le_mul_of_nonneg_left t j.le,
    mul_le_mul_of_nonneg_right b.le (dist_nonneg (x:=y) (y:=x))]

public theorem partial_earlier (h : Marked.Based a R q f) (k : clear a R m)
    (t : 0 < ε) (u : ε ≤ 1/2)
    (e : 64*dist x a ≤ Marked.windowRadius R)
    (d : ratioCost (10^121*K^2/ε) * dist x a < R)
    (o : Outside x m ε) (l : f x = quad x z) :
    ∀ i < m, K * ‖z‖ ≤ ‖critical i x‖ := by
  intro i j
  obtain ⟨y,y₀,y₁⟩ := Contraction.Carve.Clearance.earlier o t u j
  have a := partial_drop h k e d y₀
  rw [l,offset_sq,div_mul_eq_mul_div,div_le_iff₀ t] at a
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  linarith only [a,y₁]

public lemma mark_comparable (h : Marked.Based a R q f)
    (d : x ∈ ball a (Marked.windowRadius R)) (e : f x = quad x w) :
    comparable x w (q+1) 1 := by
  rintro (_|i) b
  · simp
  rw [one_mul,iterate_succ_apply,← e]
  have p := Marked.window_pos h.pos
  have j := h.schwarz le_rfl d (by omega : i < q)
  rw [e,offset_sq] at j
  rw [e]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ p
  exact j.trans (mul_le_mul_of_nonneg_right (mem_ball.mp d).le (sq_nonneg _))

end
end MandelbrotArea.Periods.Ramified
