module

public import MandelbrotArea.RamifiedEstimate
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
# Comparing inverse orbits with their own starting point throughout a regular disk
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

public lemma regular_at (h : Pull c R n f) (u : x ∈ ball c R) :
    slope id f n x ≠ 0 := unramified (fun _ l ↦ h.simple_root l u)

public lemma regular_slope (h : Pull c R n f) :
    AnalyticOnNhd ℂ (slope id f n) (ball c R) := fun z t ↦
  (NeutralCycle.an_weight n _).comp (analyticAt_id.prod (h.ana z t))

public lemma ratio_omitted (h : Pull c R n f) (l : 0 < j) (v : j < n) :
    FewHits (fun x ↦ Rigidity.point f j x / f x) c R 0 ∧
      ∀ x ∈ ball c R, Rigidity.point f j x / f x ≠ 0 := by
  have d (x) (t : x ∈ ball c R) : f x ≠ 0 := h.simple_root (l.trans v) t
  have e (x) (t : x ∈ ball c R) : Rigidity.point f j x / f x ≠ 0 :=
    div_ne_zero (h.simple_root v t) (d x t)
  refine ⟨⟨fun _ t ↦ ((Rigidity.marks h v.le).ana _ t).div (h.ana _ t)
    (d _ t),∅,le_rfl,?_⟩,e⟩
  rintro x t (w|w)
  · exact (e x t w).elim
  exact (h.apart l v.le t ((div_eq_one_iff_eq (d _ t)).mp w).symm).elim

public theorem compare_disk (L : ℝ) (b : 1 ≤ B) : ∃ K, 1 ≤ K ∧
    ∀ {c : ℂ} {n : ℕ} {R D r : ℝ} {f}, Pull c R n f → 0 < D →
      r+5*D ≤ R → r ≤ D*L → comparable c (f c) n B →
      ∀ x ∈ closedBall c r, comparable x (f x) n K := by
  obtain ⟨K,k,s⟩ := FewHits.across 0 L b
  refine ⟨K,k,?_⟩
  intro c n R D r f h a m t e x u j v
  rcases j.eq_zero_or_pos with rfl|y
  · exact le_mul_of_one_le_left (norm_nonneg _) k
  have p : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp u)
  have o : r < R := by linarith only [a,m]
  obtain ⟨w,g⟩ := ratio_omitted h y v
  have l (z) (l : z ∈ ball c R) : f z ≠ 0 := h.simple_root (y.trans v) l
  have i := s w g a m t (mem_closedBall_self p) u
    ((as_ratio (l c (mem_ball_self (p.trans_lt o)))).mpr (e j v))
  exact (as_ratio (l x (closedBall_subset_ball o u))).mp i

public lemma regular_lower (s : c ∉ attracting) (a : 0 ≤ L) (p : 0 < D)
    (l : r+7*D ≤ R) (t : R ≤ L*D)
    (h : Pull c R n f) (j : 0 < n) (k : 1 ≤ K)
    (b : ∀ x ∈ closedBall c (r+2*D), comparable x (f x) n K)
    (u : x ∈ ball c (r+D)) : 1 ≤ 10^60*K/low L * ‖slope id f n x‖ := by
  have v : dist c x < r+D := by rwa [mem_ball,dist_comm] at u
  have q : ball x D ⊆ closedBall c (r+2*D) :=
    (ball_subset_ball' (by linarith only [mem_ball.mp u] : D+dist x c ≤ r+2*D)).trans
      ball_subset_closedBall
  have y : ball x D ⊆ ball c R := q.trans (closedBall_subset_ball (by linarith only [l,p]))
  refine no_small (n := n) a s p (by linarith only [v,l,p,t])
    ((regular_slope h).mono y) (fun _ z ↦ regular_at h (y z)) ?_
  intro x z d
  obtain ⟨a',i⟩ := low_limits a
  exact (b _ (q z)).outside k a' (by linarith only [i,a']) d j
    (h.ends _ (y z)) (h.simple_root j (y z))

public theorem travel (s : 0 ≤ L) (α : 0 < A) (β : 1 ≤ B) :
    ∃ A' B' : ℝ, 0 < A' ∧ 1 ≤ B' ∧
    ∀ {c y : ℂ} {n : ℕ} {R D r : ℝ} {f}, c ∉ attracting → 0 < n → Pull c R n f →
      0 < D → r+7*D ≤ R → R ≤ L*D → comparable c (f c) n B →
      ‖mulAt c (f c) n‖ ≤ A → y ∈ closedBall c r →
      comparable y (f y) n B' ∧ ‖mulAt y (f y) n‖ ≤ A' := by
  obtain ⟨K,k,v⟩ := compare_disk L β
  let C := 10^60*K/low L
  let M := C*A+1
  have w := (low_limits s).1
  have o := one_pos.trans_le k
  have g : 0 < C := by unfold C; positivity
  have i : 1 < M := lt_add_of_pos_left _ (by positivity)
  refine ⟨Real.exp (2*Real.log M*L)*A,K,by positivity,k,?_⟩
  intro c y n R D r f a j h p l m q b u
  have x := mem_closedBall.mp u
  have y' : 0 ≤ r := dist_nonneg.trans x
  have b' := v (D := D) (r := r+2*D) h p (by linarith only [l])
    (by rw [mul_comm];linarith only [l,p,m]) q
  refine ⟨b' _ (closedBall_subset_closedBall (by linarith only [p]) u),?_⟩
  have t (x : ℂ) (b : x ∈ ball c (r+D)) := regular_lower a s p l m h j k b' b
  have e : ‖slope id f n c‖ ≤ A := b
  have o : ball c (r+D) ⊆ ball c R := ball_subset_ball (by linarith only [l,p])
  apply le_trans (harnack (by positivity : 0 < r+D) g i ((regular_slope h).mono o)
    t ((mul_le_mul_of_nonneg_left e g.le).trans (le_add_of_nonneg_right zero_le_one))
    (z := y) (by rw [mem_ball]; linarith only [x,p]) (T := L) ?_)
  · exact mul_le_mul_of_nonneg_left e (Real.exp_pos _).le
  rw [dist_comm]
  exact (show dist y c ≤ L*D by linarith only [x,l,p,m]).trans
    (mul_le_mul_of_nonneg_left (by linarith only [x]) s)

end
end MandelbrotArea.Periods.Ramified
