module

public import MandelbrotArea.AreaDisks
public import MandelbrotArea.LogarithmicLift
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
All preimages of the critical point through a fixed depth
move holomorphically on any disk free of centers up to that depth.
The proof is by iterated square roots with a specified initial value.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

variable {a z b : ℂ} {r : ℝ} {n i j : ℕ} {f g : ℂ → ℂ}

@[expose] public def clear (a : ℂ) (r : ℝ) (n : ℕ) :=
  ∀ t ∈ ball a r, ∀ i < n, critical i t ≠ 0

public structure Pull (a : ℂ) (r : ℝ) (i : ℕ) (f : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ f (ball a r)
  ends : ∀ t ∈ ball a r, (quad t)^[i] (f t) = 0

public lemma Pull.ne (p : Pull a r i f) (h : clear a r n) (u : i < n) :
    ∀ t ∈ ball a r, f t ≠ t := by
  intro t ht e
  apply h t ht _ u
  rw [critical_eq]
  exact (congrArg ((quad t)^[i]) e.symm).trans (p.ends t ht)

public lemma Pull.nonzero (p : Pull a r (i+1) f) (h : clear a r n) (u : i < n) :
    ∀ t ∈ ball a r, f t ≠ 0 := by
  intro t ht e
  have b := p.ends t ht
  rw [e,zero_start] at b
  exact h t ht _ u b

public lemma Pull.forward (p : Pull a r (i+1) f) :
    Pull a r i (fun t ↦ quad t (f t)) := by
  refine ⟨(p.ana.fun_pow 2).fun_add analyticOnNhd_id,?_⟩
  intro t ht
  exact p.ends t ht

public lemma Pull.down (p : Pull a r i f) (t : ℂ → ℂ)
    (u : AnalyticOnNhd ℂ t (ball a r)) (v : ∀ x ∈ ball a r, f x - x = t x ^ 2) :
    Pull a r (i+1) t := by
  refine ⟨u,fun x hx ↦ ?_⟩
  rw [iterate_succ_apply,quad,← v x hx,sub_add_cancel]
  exact p.ends x hx

public theorem moving (h : clear a r n) (u : i ≤ n) (p : (quad a)^[i] z = 0)
    (y : 0 < r) : ∃ f, Pull a r i f ∧ f a = z := by
  induction i generalizing z with
  | zero =>
    exact ⟨fun _ ↦ 0,⟨analyticOnNhd_const,fun _ _ ↦ rfl⟩,p.symm⟩
  | succ i ih =>
    obtain ⟨g,k,e⟩ := ih (Nat.le_of_succ_le u) (z := quad a z) p
    have f := k.ana.fun_sub analyticOnNhd_id
    have l (t) (ht : t ∈ ball a r) := sub_ne_zero.mpr (k.ne h u t ht)
    obtain ⟨w,t,_,m⟩ := f.exists_root l (by decide : (2:ℕ) ≠ 0)
    have j := m a (mem_ball_self y)
    rw [e,quad,add_sub_cancel_right] at j
    rcases eq_or_eq_neg_of_sq_eq_sq z (w a) j with b|b
    · exact ⟨w,k.down w t m,b.symm⟩
    · exact ⟨-w,k.down (-w) t.neg (by simpa only [Pi.neg_apply,neg_sq] using m),b.symm⟩

public lemma Pull.unique (p : Pull a r i f) (q : Pull a r i g)
    (h : clear a r n) (u : i ≤ n) (hb : b ∈ ball a r) (e : f b = g b) :
    EqOn f g (ball a r) := by
  induction i generalizing f g with
  | zero => exact fun t ht ↦ (p.ends t ht).trans (q.ends t ht).symm
  | succ i ih =>
    have j := ih p.forward q.forward (Nat.le_of_succ_le u) (by rw [e])
    apply p.ana.eqOn_of_preconnected_of_eventuallyEq q.ana
      (convex_ball a r).isPreconnected hb
    have m : f b + g b ≠ 0 := by
      rw [e,← two_mul]
      exact mul_ne_zero two_ne_zero (q.nonzero h u b hb)
    filter_upwards [isOpen_ball.mem_nhds hb,
      ((p.ana b hb).continuousAt.add (q.ana b hb).continuousAt).eventually_ne m] with t ht nt
    have k : f t ^ 2 = g t ^ 2 := add_right_cancel (j ht : f t ^ 2+t = g t ^ 2+t)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp k).resolve_right fun x ↦
      nt (show f t + g t = 0 from by rw [x,neg_add_cancel])

public lemma depth_lt (h : clear a r n) (hb : b ∈ ball a r) (u : i < j) (v : j ≤ n)
    (p : (quad b)^[i] z = 0) (q : (quad b)^[j] z = 0) : False := by
  rw [show j = (j-i-1+1)+i by omega,iterate_add_apply,p,zero_start] at q
  exact h b hb (j-i-1) (by omega) q

public lemma Pull.distinct (p : Pull a r i f) (q : Pull a r j g)
    (h : clear a r n) (u : i ≤ n) (v : j ≤ n) (y : 0 < r) (e : f a ≠ g a) :
    ∀ b ∈ ball a r, f b ≠ g b := by
  intro b hb k
  rcases lt_trichotomy i j with l|l|l
  · exact depth_lt h hb l v (p.ends b hb) (by rw [k]; exact q.ends b hb)
  · subst j; exact e (p.unique q h u hb k (mem_ball_self y))
  · exact depth_lt h hb l u (q.ends b hb) (by rw [← k]; exact p.ends b hb)

end
end MandelbrotArea.Schottky
