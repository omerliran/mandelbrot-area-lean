module

public import MandelbrotArea.RamifiedFinite
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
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
# Continuing a nearby root for a bounded number of additional steps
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

public lemma lift_from (s : x ∈ ball a r)
    (h : Pull a r q f) (v : ∀ t ∈ ball a r, ∀ i < j, critical i t ≠ f t)
    (k : (quad x)^[j] z = f x) :
    ∃ g, Pull a r (q+j) g ∧ g x = z := by
  have aux : ∃ g, Pull a r (q+j) g ∧ g x = z ∧
      ∀ t ∈ ball a r, (quad t)^[j] (g t) = f t := by
    induction j generalizing z with
    | zero => exact ⟨f,h,k.symm,fun _ _ ↦ rfl⟩
    | succ j ih =>
      rw [iterate_succ_apply] at k
      obtain ⟨g,w,e,d⟩ := ih (fun t m i l ↦ v t m i (by omega)) k
      have l (t) (m : t ∈ ball a r) : g t - t ≠ 0 := by
        intro b
        have y := d t m
        rw [sub_eq_zero.mp b,← critical_eq] at y
        exact v t m j (by omega) y
      obtain ⟨G,u,_,b⟩ := (w.ana.fun_sub analyticOnNhd_id).exists_root l
        (by decide : (2:ℕ) ≠ 0)
      have i := b x s
      rw [e,quad,add_sub_cancel_right] at i
      have y (t) (m : t ∈ ball a r) : quad t (G t) = g t := by
        rw [quad,← b t m,sub_add_cancel]
      rcases eq_or_eq_neg_of_sq_eq_sq z (G x) i with i|i
      · exact ⟨G,w.down G u b,i.symm,fun t m ↦ by rw [iterate_succ_apply,y t m,d t m]⟩
      refine ⟨-G,w.down (-G) u.neg (by simpa only [Pi.neg_apply,neg_sq] using b),i.symm,?_⟩
      intro t m
      rw [iterate_succ_apply,Pi.neg_apply,show quad t (-G t) = g t by
        simpa only [quad,neg_sq] using y t m,d t m]
  exact aux.imp fun _ b ↦ ⟨b.1,b.2.1⟩

public lemma variation (p : 0 < R) (l : R ≤ 1) (v : ‖a‖ ≤ 2) (s : Pull a R q f)
    (h : x ∈ ball a R) : R * dist (f x) (f a) ≤ 8 * dist x a := by
  have b (x : ℂ) (m : x ∈ ball a R) : ‖f x‖ ≤ 4 := by
    have z := dist_triangle x a 0
    rw [dist_zero_right,dist_zero_right] at z
    exact bounded_root (by linarith only [z,v,l,mem_ball.mp m]) (s.ends _ m)
  have d : MapsTo f (ball a R) (closedBall (f a) 8) := by
    intro y u
    rw [mem_closedBall]
    have j := dist_triangle (f y) 0 (f a)
    rw [dist_zero_right,dist_zero_left] at j
    linarith only [j,b y u,b _ (mem_ball_self p)]
  have j := Complex.dist_le_div_mul_dist_of_mapsTo_ball s.ana.differentiableOn d h
  rw [div_mul_eq_mul_div,le_div_iff₀' p] at j
  exact j

public theorem Initial.extend (s : Initial c N η) (l : j ≤ N) (d : dist a c < η)
    (v : ‖a‖ ≤ 2) (p : 0 < r) (t : r ≤ η) (b : R ≤ 1) (u : 16*r ≤ η*R)
    (w : clear a R q) (k : x ∈ ball a r) (o : dist y x < η)
    (e : (quad x)^[q+j] y = 0) : ∃ g, Pull a r (q+j) g ∧ g x = y := by
  have m := s.pos
  have R₀ : 0 < R := pos_of_mul_pos_right (by linarith only [p,u] : 0 < η*R) m.le
  have i : ball a r ⊆ ball a R :=
    ball_subset_ball (by linarith only [u,mul_le_mul_of_nonneg_right s.small R₀.le,p])
  rw [iterate_add_apply] at e
  obtain ⟨f,h,f₀⟩ := Punctures.extend w (i k) le_rfl e
  refine lift_from k (Route.restrict h i) ?_ f₀.symm
  have near (z) (b : z ∈ ball a r) : dist z c < 3*η :=
    (dist_triangle z a c).trans_lt (by linarith only [m,t,d,mem_ball.mp b])
  intro z a' n w e
  have j := s.apart (near _ k) (near _ a') o j l n w
  rw [← f₀,e] at j
  have w₀ := variation R₀ b v h (i k)
  have w₁ := variation R₀ b v h (i a')
  linarith only [u,w₀,w₁,mem_ball.mp k,mem_ball.mp a',mul_lt_mul_of_pos_left j R₀,
    mul_le_mul_of_nonneg_left (dist_triangle_right (f x) (f z) (f a)) R₀.le]

end
end MandelbrotArea.Periods.Ramified
