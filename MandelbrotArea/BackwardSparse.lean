module

public import MandelbrotArea.BackwardEntry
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
# A first entry bound counting only the nearby critical images
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

/-- Only one specific round trapping disk needs to be excluded. -/
@[expose] public def Untrapped (c : ℂ) (r : ℝ) (i : ℕ) :=
  ¬ MapsTo ((quad c)^[i+1]) (ball 0 (9*r/4)) (closedBall 0 (2*r))

public lemma untrapped (s : c ∉ test (i+1)) (b : 0 < r) : Untrapped c r i :=
  fun t ↦ s (disk_attracts (z:=0) (r:=2*r) (R:=9*r/4) (by positivity) (by linarith) t)

public lemma miss_of_untrapped (u : Pullback c w i R g) (p : R ≤ r)
    (t : ‖w‖ ≤ r) (s : Untrapped c r i) :
    ∃ z ∉ g '' disk, dist z c < (9*r/4)^2 := by
  by_contra! j
  apply s
  intro x hx
  have k : dist (quad c x) c < (9*r/4)^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hx) (norm_nonneg _) (by decide)
  obtain ⟨x',m,h⟩ : quad c x ∈ g '' disk := by
    by_contra f
    exact k.not_ge (j _ f)
  rw [iterate_succ_apply,← h,u.solves _ m,mem_closedBall,dist_zero_right]
  linarith only [norm_add_le w ((R:ℂ)*x'),inner u.pos m,p,t]

public theorem margin_of_untrapped (u : Pullback c w i R g) (p : R ≤ r)
    (t : ‖w‖ ≤ r) (s : Untrapped c r i) (a : r^2 ≤ dist (g 0) c) :
    c ∉ restrict g (1/32) '' disk := by
  have y := u.pos.trans_le p
  obtain ⟨z,b,e⟩ := miss_of_untrapped u p t s
  rintro ⟨x,h,f⟩
  let v := ((1/32:ℝ):ℂ)*x
  change g v = c at f
  have m : ‖v‖ < 1/32 := inner (by norm_num) h
  have k := (show Sheet g from ⟨u.ana,u.inj⟩).increment b (m.trans (by norm_num))
  have o : stretch ‖v‖ - 1 ≤ 1/7 := by
    have d := stretch_mono (norm_nonneg _) m.le (by norm_num)
    have e : stretch (1/32) - 1 ≤ 1/7 := by norm_num [stretch]
    linarith only [d,e]
  have j := k.trans (mul_le_mul_of_nonneg_right o dist_nonneg)
  rw [f,dist_comm] at j
  linarith only [j,a,e,dist_triangle_right (g 0) z c,sq_pos_of_pos y]

public theorem margin (u : Pullback c w i R g) (p : R ≤ r)
    (t : ‖w‖ ≤ r) (s : c ∉ test (i+1)) (a : r^2 ≤ dist (g 0) c) :
    c ∉ restrict g (1/32) '' disk := by
  exact margin_of_untrapped u p t (untrapped s (u.pos.trans_le p)) a

public lemma Tail.single_of_untrapped (u : Tail c w z n i R) (l : i < n) (p : R ≤ r)
    (t : ‖w‖ ≤ r) (s : Untrapped c r i) (a : Clear c z n r) :
    Tail c w z n (i+1) (R*(1/32)) := by
  have y := u
  obtain ⟨g,h,b⟩ := y
  have m : r^2 ≤ dist (g 0) c := by
    have := h.pos.trans_le p
    rw [b,show n-i=n-(i+1)+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
      add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ this.le (a _ (by omega)) _
  refine advance (narrow h (by norm_num) (by norm_num)) ?_ (margin_of_untrapped h p t s m)
  rw [restrict,mul_zero,b,show n-i=n-(i+1)+1 by omega,iterate_succ_apply']

public lemma Tail.single (u : Tail c w z n i R) (l : i < n) (p : R ≤ r)
    (t : ‖w‖ ≤ r) (s : NoShort c n) (a : Clear c z n r) :
    Tail c w z n (i+1) (R*(1/32)) := by
  have v := u
  obtain ⟨g,h,_⟩ := v
  exact u.single_of_untrapped l p t (untrapped (s _ l)
    (h.pos.trans_le p)) a

end
end MandelbrotArea.Periods.Backward
