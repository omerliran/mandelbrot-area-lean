module

public import MandelbrotArea.RamifiedOpenStep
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
# A bound requiring just a derivative bound and an increase of radius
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

/-- No clearance and no orbit comparison assumption. -/
public theorem jump_score (α : 0 < A) (v : 0 < ε) :
    ∃ W B : ℝ, 0 < W ∧ 1 ≤ B ∧ ∀ {c z : ℂ} {q : ℕ} {H : ↑components},
      InfiniteReturns c → 0 < q → (quad c)^[q+1] z = 0 → Stops c z (q+1) H →
      (1+ε)*reach c z (q+1) < radius c z (q+1) 1 →
      comparable c z (q+1) B ∧ (‖mulAt c z (q+1)‖ ≤ A → score c H ≤ W) := by
  let δ := min ε (1/2)
  have t : 0 < δ := lt_min v (by norm_num)
  obtain ⟨L,l,m⟩ := small_scale t
  have l₀ := one_pos.trans_le l
  obtain ⟨B,b,j⟩ := compare_reverse (8*L)
  obtain ⟨A',B',a',_,o⟩ := travel (by positivity : 0 ≤ 8*L) α b
  obtain ⟨W,p,y⟩ := last_bound l₀.le a'
  refine ⟨W^2,B,sq_pos_of_pos p,b,?_⟩
  intro c z q H s u e h g
  let a := (central H).val
  have k : 0 < dist c a := center_dist_pos s.exceptional_mem.2 H
  obtain ⟨d,r⟩ := segment (dist_pos.mp k) l
  have i := norm_pos_iff.mpr r.nz
  have y₀ := m a c d r
  have y₁ : (1+δ)*reach c z (q+1) < radius c z (q+1) 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left _ _) _)
      (positive s (Nat.succ_pos _) e).le) g
  obtain ⟨f,F,H₀,G,b₀,_,j₀,k₀⟩ := segment_root s h e r t (min_le_right _ _) u y₁ y₀
  have d₀ := r.last
  have d₁ := r.length
  have d₂ : 0 < ‖d‖/8 := by positivity
  have d₃ : dist (a+d) c + 7*(‖d‖/8) ≤ dist c a-‖d‖/8 :=
    by rw [d₀,d₁];linarith
  have d₄ : dist c a - ‖d‖/8 ≤ 8*L*(‖d‖/8) := by rw [d₁];linarith only [i]
  have z₀ := mem_closedBall.mpr (le_refl (dist (a+d) c))
  have m' := j G d₂ (r := dist (a+d) c) (by linarith only [d₃,d₂])
    (by linarith only [d₀,i]) z₀ k₀
  refine ⟨by rwa [b₀] at m',?_⟩
  intro j'
  obtain ⟨_,r₀⟩ := o s.exceptional_mem.2 (Nat.succ_pos _) G d₂ d₃ d₄ m' (by rwa [b₀]) z₀
  have l' := h.full s e (lt_trans
    (by linarith only [mul_pos t (positive s (Nat.succ_pos _) e)]) y₁)
  have a₀ : dist (a+d) a = ‖d‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  apply pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
  rw [jac,l',Nat.add_sub_cancel]
  exact y s.exceptional_mem.2 H₀.pos H₀.width H₀.pull H₀.base
    (dist_pos.mp (by rwa [a₀])) (by rwa [a₀]) (by rw [a₀,d₁]) j₀ k₀ r₀

public theorem first_change (s : InfiniteReturns c) (k : ¬Ample c) (α : 0 < A) (d : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {z}, 1 < n → ‖z‖ < r → (quad c)^[n] z = 0 →
      ‖mulAt c z n‖ ≤ A → radius c z n 1 ≤ (1+ε) * reach c z n := by
  obtain ⟨W,_,p,_,h⟩ := jump_score α d
  have t : {H | score c H ≤ W}.Finite := not_infinite.mp (fun w ↦ k (infinite_scores p w))
  obtain ⟨δ,b,v⟩ := excludes s t
  refine ⟨δ,b,?_⟩
  intro n z w l e u
  rcases n with _|q
  · omega
  obtain ⟨H,t⟩ := stops s (Nat.succ_pos q) e
  exact le_of_not_gt fun j ↦ v (Nat.succ_pos q) e l t ((h s (by omega) e t j).2 u)

end
end MandelbrotArea.Periods.Ramified
