module

public import MandelbrotArea.BackwardOmission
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
# One nearby critical image controls every remaining extension through twice its time
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

@[expose] public def Clear (c z : ℂ) (n : ℕ) (r : ℝ) :=
  ∀ j < n, r ≤ ‖(quad c)^[j] z‖

@[expose] public def Tail (c w z : ℂ) (n i : ℕ) (R : ℝ) :=
  Inverse c w ((quad c)^[n-i] z) i R

public lemma Tail.next (h : Tail c w z n i R) (l : i ≤ j) (u : j ≤ n)
    (e : ∀ k, i ≤ k → k < j → R ≤ dist (critical k c) w) : Tail c w z n j R := by
  obtain ⟨g,a,b⟩ := h
  refine Backward.extend a l ?_ ?_
  · rw [← iterate_add_apply,show j-i+(n-j) = n-i by omega,b]
  rintro k v ⟨x,m,t⟩
  have y := a.solves x m
  rw [t,critical_eq,← iterate_add_apply,← critical_eq] at y
  have d := e (i+k) (by omega) (by omega)
  rw [y,dist_eq_norm,add_sub_cancel_left] at d
  exact d.not_gt (inner a.pos m)

public lemma post_clear (h : Pullback c w i R g) (b : g 0 = (quad c)^[n-i] z)
    (l : i ≤ n) (p : Clear c z n (a^2*R)) (a2 : 2 ≤ a) (e : ‖w‖ ≤ R/3)
    (u : dist (critical i c) w < R) (v : 0 < k) (j : k ≤ i) (t : ‖x‖ < fraction a) :
    g x ≠ critical k c := by
  intro d
  have s : a^2*R ≤ ‖((quad c)^[i-k] ∘ g) 0‖ := by
    rw [comp_apply,b,← iterate_add_apply]
    exact p _ (by omega)
  have m := avoids_from (through h j) v a2 s t
  rw [comp_apply,d,critical_eq,← iterate_add_apply,Nat.sub_add_cancel j,← critical_eq] at m
  have w' := dist_triangle (critical i c) w 0
  rw [dist_zero_right,dist_zero_right] at w'
  linarith only [u,e,m,w']

public theorem Tail.barrier (h : Tail c w z n i R) (l : i < n) (j : n ≤ 2*i+1)
    (s : NoShort c n) (p : Clear c z n (a^2*R)) (a2 : 2 ≤ a) (e : ‖w‖ ≤ R/3)
    (u : dist (critical i c) w < R) : Inverse c w z n (R*fraction a) := by
  obtain ⟨g,b,y⟩ := h
  obtain ⟨q,v⟩ := fraction_range a2
  refine Backward.extend (narrow b q v) l.le (by simp [restrict,y]) ?_
  rintro k hk ⟨x,t,d⟩
  have r := inner q t
  rcases k.eq_zero_or_pos with h0|h0
  · subst k
    have m : (a^2*R)^2 ≤ dist (g 0) c := by
      rw [y,show n-i=(n-i-1)+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
        add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ (by have := b.pos; positivity) (p _ (by omega)) _
    exact avoids_value b (s (i+1) l) e a2 m r d
  exact post_clear b y l.le p a2 e u h0 (by omega) r d

end
end MandelbrotArea.Periods.Backward
