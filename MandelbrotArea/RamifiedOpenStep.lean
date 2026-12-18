module

public import MandelbrotArea.RamifiedSuffixRadius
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
# Opening a branch at a strict increase of radius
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

public lemma long_disk (s : InfiniteReturns c) (h : Stops c z (q+1) H)
    (e : (quad c)^[q+1] z = 0) (p : 0 < q)
    (d : 0 < ε) (u : ε ≤ 1/2)
    (v : (1+ε)*reach c z (q+1) < radius c z (q+1) 1) :
    ∃ f, Pull c ((1+ε)*dist c (central H).val) q f ∧ f c = quad c z ∧
      Marked.Based (central H).val (ε*dist c (central H).val) q f := by
  have a := center_dist_pos s.exceptional_mem.2 H
  rw [← h.dist_eq] at v
  obtain ⟨f,w,m,k⟩ := h.longer s e p (by rw [← h.dist_eq]; linarith only [mul_pos d a]) v
  have r : ε*dist c (central H).val ≤ 1 :=
    (mul_le_mul u (h.small s e) a.le (by norm_num)).trans (by norm_num)
  exact ⟨f,w,m,mul_pos d a,r,Route.restrict w (ball_subset_ball' (by
    rw [dist_comm (central H).val]; exact le_of_eq (by ring))),k⟩

/-- The preimage itself is comparable at the point on the segment, even if
no comparability condition was given at the original parameter. -/
public lemma segment_root (s : InfiniteReturns c) (h : Stops c z (q+1) H)
    (e : (quad c)^[q+1] z = 0) (l : Segment c (central H).val d L)
    (o : 0 < ε) (y : ε ≤ 1/2) (p : 0 < q)
    (v : (1+ε)*reach c z (q+1) < radius c z (q+1) 1)
    (w : 64*‖d‖ ≤ Marked.windowRadius (ε*dist c (central H).val)) :
    ∃ f g, Marked.Based (central H).val (ε*dist c (central H).val) q f ∧
      Pull c (dist c (central H).val - ‖d‖/8) (q+1) g ∧ g c = z ∧
      (central H).val+d ∈ ball c (dist c (central H).val - ‖d‖/8) ∧
      f ((central H).val+d) = quad ((central H).val+d) (g ((central H).val+d)) ∧
      comparable ((central H).val+d) (g ((central H).val+d)) (q+1) 1 := by
  obtain ⟨f,f₀,f₁,u⟩ := long_disk s h e p o y v
  have i := norm_pos_iff.mpr l.nz
  obtain ⟨g,g₀,g₁⟩ := regular_of_lt s (Nat.succ_pos _) e
    (R := dist c (central H).val - ‖d‖/8) (by rw [← h.dist_eq];linarith only [i])
  have t₀ : (central H).val+d ∈ ball c (dist c (central H).val - ‖d‖/8) :=
    mem_ball.mpr (by rw [l.last,l.length];linarith only [i])
  have t₁ := mul_pos o (center_dist_pos s.exceptional_mem.2 H)
  have b := match_at (b := 0) f₀ g₀ (by linarith only [t₁,i]) (by rwa [g₁,iterate_one]) t₀
  rw [iterate_one] at b
  refine ⟨f,g,u,g₀,g₁,t₀,b,mark_comparable u ?_ b⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  linarith only [i,w]

public theorem compare_reverse (L : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c x : ℂ} {n : ℕ} {R D r : ℝ} {g}, Pull c R n g → 0 < D →
      r+5*D ≤ R → r ≤ D*L → x ∈ closedBall c r → comparable x (g x) n 1 →
      comparable c (g c) n K := by
  obtain ⟨K,k,s⟩ := FewHits.across 0 L le_rfl
  refine ⟨K,k,?_⟩
  intro c x n R D r g h a m t u e j v
  rcases j.eq_zero_or_pos with rfl|y
  · exact le_mul_of_one_le_left (norm_nonneg _) k
  have p : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp u)
  have o : r < R := by linarith only [a,m]
  obtain ⟨w,b⟩ := ratio_omitted h y v
  have l (z) (l : z ∈ ball c R) : g z ≠ 0 := h.simple_root (y.trans v) l
  have i := s w b a m t u (mem_closedBall_self p)
    ((as_ratio (l x (closedBall_subset_ball o u))).mpr (e j v))
  exact (as_ratio (l c (mem_ball_self (p.trans_lt o)))).mp i

end
end MandelbrotArea.Periods.Ramified
