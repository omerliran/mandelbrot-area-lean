module

public import MandelbrotArea.RamifiedEarlyDrop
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
# A fast suffix with a lower bound only on the early critical values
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

variable {m N : ℕ} {η : ℝ}

public structure Rapid (x w : ℂ) (m q b : ℕ) (K : ℝ) : Prop where
  nz : 0 < ‖w‖
  endpt : (quad x)^[q+1] w = 0
  fast : 128 < ‖mulAt x w (q+1)‖
  high : ∀ i < m, (256*K+2)*‖w‖ ≤ ‖critical i x‖
  hit : ∃ i < b, dist (critical i x) w < ‖w‖

public lemma Rapid.small (s : Rapid x w m q b K) (v : 0 < m) (p : ‖x‖ ≤ 4)
    (u : 4*L ≤ η*K) (t : 0 < η) : L*‖w‖ < η := by
  have a := s.high 0 v
  change _ ≤ ‖x‖ at a
  linarith only [mul_le_mul_of_nonneg_right u s.nz.le,mul_le_mul_of_nonneg_left a t.le,
    mul_le_mul_of_nonneg_left p t.le,mul_pos t s.nz,t]

public lemma Rapid.excludes (s : Rapid x w m q b K) (k : 1 ≤ K)
    (h : Initial c N η) (d : dist x c < 3*η) (u : 2*‖w‖ < η) (l : j ≤ m+N) :
    critical j x ≠ 0 := by
  intro y
  have e (i) (l : i < m) : 2*‖w‖ ≤ ‖critical i x‖ := by
    linarith only [s.high i l,mul_le_mul_of_nonneg_right k s.nz.le,s.nz]
  have v := h.early d u l e (by rw [y,norm_zero]; exact h.pos.le)
  obtain ⟨i,_,k⟩ := s.hit
  obtain ⟨n,l,r⟩ := repeats y i
  rw [r] at k
  rcases l.eq_or_lt with rfl|d
  · rw [y,dist_zero_left] at k
    exact lt_irrefl _ k
  have a := dist_triangle (critical n x) w 0
  rw [dist_zero_right,dist_zero_right] at a
  linarith only [v n d,k,a]

public lemma Rapid.order (s : Rapid x w m q b K)
    (h : Initial c N η) (d : dist x c < 3*η)
    (k : 1 ≤ L) (v : L ≤ K) (t : (256*L+2)*‖w‖ < η)
    (u : m ≤ q) (p : q ≤ m+N)
    (o : ∀ i, m ≤ i → i ≤ m+N → ∀ y, (quad x)^[i] y = 0 → y ≠ quad x w →
      dist x (quad x w) ≤ L * dist x y) :
    m+N+1 < b := by
  obtain ⟨i,l,e⟩ := s.hit
  have a := dist_triangle (critical i x) w 0
  rw [dist_zero_right,dist_zero_right] at a
  have j : ‖critical i x‖ < 2*‖w‖ := by linarith only [a,e]
  have w₀ := s.nz
  have z₀ := mul_le_mul_of_nonneg_right k w₀.le
  have b₀ (j) (n : j < m) : (256*L+2)*‖w‖ ≤ ‖critical j x‖ := by
    linarith only [s.high j n,mul_le_mul_of_nonneg_right v w₀.le]
  have r : m ≤ i := le_of_not_gt fun h ↦ by linarith only [j,b₀ _ h,z₀,w₀]
  by_contra! b'
  have g : i ≤ m+N := by omega
  have f := h.early d t g b₀ (by linarith only [j,t,z₀,w₀])
  rcases eq_or_ne i q with rfl|r'
  · exact j.not_ge (activated w₀ k f s.endpt s.fast (o i r g))
  have k' := one_pos.trans_le k
  have v' (n) (n' : n < i) : 256*L*‖w‖ ≤ dist (critical n x) (critical i x) := by
    have d' := dist_triangle (critical n x) (critical i x) 0
    rw [dist_zero_right,dist_zero_right] at d'
    linarith only [d',j,f n n']
  obtain ⟨y,y₀,_,y₁⟩ := root_distance (by positivity : 0 < 256*L*‖w‖)
    (by linarith only [w₀,z₀,j]) v'
  have a₀ := s.endpt
  rw [iterate_succ_apply] at a₀
  have r₀ : η ≤ ‖(quad x)^[i] (quad x w)‖ := by
    rcases r'.lt_or_gt with e|e
    · by_contra! n
      have y := h.quiet d n e (by omega) (w := quad x w) rfl
      rw [a₀,norm_zero] at y
      exact h.pos.not_gt y
    exact (h.quiet d (by rw [norm_zero]; exact h.pos) e (by omega) a₀).le
  have c' := dist_triangle ((quad x)^[i] (quad x w)) (critical i x) 0
  rw [dist_zero_right,dist_zero_right] at c'
  have a₁ := y₁ (quad x w) (.inr (by linarith only [t,r₀,j,c']))
  have a₂ := o i r g _ y₀ (by
    intro h₀
    rw [← h₀,y₀,norm_zero] at r₀
    exact h.pos.not_ge r₀)
  rw [offset_sq] at a₁ a₂
  linarith only [a₁,mul_le_mul_of_nonneg_right a₂ w₀.le,
    mul_lt_mul_of_pos_right j (sq_pos_of_pos w₀),pow_pos w₀ 3]

end
end MandelbrotArea.Periods.Ramified
