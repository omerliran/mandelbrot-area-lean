module

public import MandelbrotArea.RamifiedPause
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
# A uniform obstruction beyond any fixed extra number of steps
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

variable {η : ℝ} {N : ℕ}

public lemma Fast.no_hit (s : Fast x z w q b K) (k : 1 ≤ K) (h : Initial c N η)
    (m : (256*K+2)*‖w‖ < η) (d : dist x c < 3*η)
    (v : q < i) (l : i ≤ q+N)
    (o : ∀ y, (quad x)^[i] y = 0 → dist x (quad x w) ≤ K * dist x y) :
    ‖w‖ ≤ dist (critical i x) w := by
  by_contra! b
  have r := mul_le_mul_of_nonneg_right k s.nz.le
  have y := dist_triangle (critical i x) w 0
  rw [dist_zero_right,dist_zero_right] at y
  have p : ‖critical i x‖ < 2*‖w‖ := by linarith only [b,y]
  have a : ‖critical i x‖ ≤ η := by linarith only [r,m,p,s.nz]
  have j := h.early d m l s.high a
  have k' := one_pos.trans_le k
  have u (j' : ℕ) (l' : j' < i) : (256*K)*‖w‖ ≤ dist (critical j' x) (critical i x) := by
    have d' := dist_triangle (critical j' x) (critical i x) 0
    rw [dist_zero_right,dist_zero_right] at d'
    linarith only [d',p,j j' l']
  have z' := s.nz
  obtain ⟨y,g,_,t⟩ := root_distance (by positivity : 0 < (256*K)*‖w‖)
    (by linarith only [z',r,p]) u
  have e : η < ‖(quad x)^[i] (quad x w)‖ := by
    have e := s.endpt
    rw [iterate_succ_apply] at e
    exact h.quiet d (by rw [norm_zero]; exact h.pos) v (by omega) e
  have c' := dist_triangle ((quad x)^[i] (quad x w)) (critical i x) 0
  rw [dist_zero_right,dist_zero_right] at c'
  have a₀ := t (quad x w) (.inr (by linarith only [m,e,p,c']))
  have a₁ := o _ g
  rw [offset_sq] at a₀ a₁
  linarith only [a₀,mul_le_mul_of_nonneg_right a₁ s.nz.le,
    mul_lt_mul_of_pos_right p (sq_pos_of_pos s.nz),pow_pos s.nz 3]

public lemma Patch.more (s : Patch a x q b R K f) (k : L ≤ K) :
    Patch a x q b R L f := by
  refine ⟨s.anchor,s.dist_pos,s.size,s.window,?_⟩
  intro y v
  obtain ⟨z,w,o,l⟩ := s.fast y v
  exact ⟨z,w,o,l.weaken k⟩

public theorem Patch.wait :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {a x c : ℂ} {q b N : ℕ} {R T η K : ℝ} {f},
      Patch a x q b R K f → Initial c N η → dist a c < η → R ≤ η → 0 < q →
      ‖a‖ ≤ 2 → T ≤ 1 → 16*R ≤ η*T → clear a T q →
      L ≤ K → 4*(256*L+2) ≤ η*K →
      q+1+N < b := by
  obtain ⟨L,l,r⟩ := other_roots
  refine ⟨L,l,?_⟩
  intro a x c q b N R T η K f s h d m p v u w e k t
  have k₀ := l.trans k
  have k₁ : 8 ≤ η*K := by linarith only [t,l]
  have x₀ : x ∈ ball a R := mem_ball.mpr (by linarith only [s.size,s.dist_pos])
  have d₀ := mem_ball.mp x₀
  have v₀ : ‖x‖ ≤ 4 := by
    have b := dist_triangle x a 0
    rw [dist_zero_right,dist_zero_right] at b
    linarith only [b,d₀,v,s.anchor.small]
  have y₀ : dist x c < 3*η := by linarith only [d,m,h.pos,d₀,dist_triangle x a c]
  have h₀ := s.anchor
  have t₀ := s.misses k₀
  obtain ⟨z,w',a',g⟩ := s.fast x (mem_ball_self (div_pos s.dist_pos (by norm_num)))
  have g' := g.weaken k
  have b₀ : (256*L+2)*‖w'‖ < η := g.small p v₀ t h.pos

  have C (i) (l₀ : i ≤ q+N) (y)
      (o : ∃ g, Pull a R i g ∧ g x = y) (ne : y ≠ f x) :
      dist x (f x) ≤ L * dist x y := by
    obtain ⟨G,u',b⟩ := o
    have j (z : ℂ) (a' : z ∈ ball a R) : f z ≠ G z := by
      intro H
      rcases lt_trichotomy i q with l|eq|l
      · apply h₀.pull.simple_root l a'
        change (quad z)^[i] (f z) = 0
        rw [H,u'.ends z a']
      · subst i
        exact ne (b.symm.trans (u'.unique h₀.pull h₀.free le_rfl a' H.symm x₀))
      apply u'.simple_root l a'
      change (quad z)^[q] (G z) = 0
      rw [← H,h₀.pull.ends z a']
    rw [← b]
    exact r h₀.pos h₀.small s.dist_pos s.size s.window rfl h₀.pull h₀.base t₀
      (s.misses_more k₀ h d m k₁ p v l₀) u' j
  have base (y) (p : (quad x)^[q] y = 0) (e : y ≠ quad x w') :
      dist x (quad x w') ≤ L * dist x y := by
    rw [← a'] at e ⊢
    exact C q (by omega) y (Punctures.extend h₀.free x₀ le_rfl p) e
  obtain ⟨i,j,o,g₀⟩ := g'.later l base
  by_contra! a₀
  have i₀ : i ≤ q+N := by omega
  refine g₀.not_ge (g'.no_hit l h b₀ y₀ o i₀ ?_)
  intro y e₀
  have t₂ : ‖w'‖ < η := by linarith only [b₀,mul_le_mul_of_nonneg_right l g.nz.le,g.nz]
  rcases lt_or_ge (dist y x) η with l₀|l₀
  · rw [← a']
    have o₀ : ∃ u, Pull a R i u ∧ u x = y := by
      rw [show i = q+(i-q) by omega] at e₀ ⊢
      exact h.extend (by omega) d v h₀.pos m u w e x₀ l₀ e₀
    refine C i i₀ y o₀ ?_
    intro l
    have e' := h₀.pull.ends _ x₀
    have a₁ := h.quiet y₀ (by rw [norm_zero]; exact h.pos) o (by omega) e'
    rw [← l,e₀,norm_zero] at a₁
    exact h.pos.not_gt a₁
  rw [dist_comm y] at l₀
  rw [offset_sq,sq]
  exact (mul_le_of_le_one_right g.nz.le (t₂.le.trans h.small)).trans
    (t₂.le.trans (l₀.trans (le_mul_of_one_le_left dist_nonneg l)))

end
end MandelbrotArea.Periods.Ramified
