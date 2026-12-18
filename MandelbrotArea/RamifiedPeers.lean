module

public import MandelbrotArea.RamifiedActivation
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
# A uniform comparison at parameters with no nearby center of the marked period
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

/-- No occurrence of two contacts on a sufficiently small parameter ball. -/
public lemma at_most_one (p : 0 < R) (v : R ≤ 1)
    (m : 3*r ≤ R/2) (t : 4*r ≤ Marked.windowRadius (R/2))
    (k : dist x a = r) (s : Pull a R q g)
    (y₀ : y ∈ ball x (2*r)) (z₀ : z ∈ ball x (2*r)) (y₁ : g y = y) (z₁ : g z = z) :
    y = z := by
  have u : ball y (R/2) ⊆ ball a R := ball_subset_ball' (by
    linarith only [m,k,dist_triangle y x a,mem_ball.mp y₀])
  have h : Marked.Based y (R/2) q g :=
    ⟨half_pos p,by linarith only [v],Route.restrict s u,y₁⟩
  exact h.unique (mem_ball.mpr (by
    linarith only [t,dist_triangle_right z y x,mem_ball.mp y₀,mem_ball.mp z₀])) z₁

public theorem scarce (p : 0 < R) (v : R ≤ 1)
    (m : 3*r ≤ R/2) (t : 4*r ≤ Marked.windowRadius (R/2))
    (k : dist x a = r) (s : Pull a R q f) (u : Pull a R i g)
    (j : ∀ z ∈ ball a R, f z ≠ g z) :
    FewHits (fun z ↦ (g z-z)/(g z-f z)) x (2*r) 2 := by
  classical
  have b : ball x (2*r) ⊆ ball a R := ball_subset_ball' (by linarith only [p,m,k])
  refine ⟨fun z l ↦ ((u.ana _ (b l)).sub analyticAt_id).div
    ((u.ana _ (b l)).sub (s.ana _ (b l))) (sub_ne_zero.mpr (j _ (b l)).symm),?_⟩
  have a' {p' : ℕ} (F) (h : Pull a R p' F) : ∃ y, ∀ z ∈ ball x (2*r), F z = z → z = y := by
    by_cases e : ∃ y ∈ ball x (2*r), F y = y
    · obtain ⟨y,l,w⟩ := e
      exact ⟨y,fun z d o ↦ at_most_one p v m t k h d l o w⟩
    exact ⟨x,fun z l w ↦ (e ⟨z,l,w⟩).elim⟩
  obtain ⟨y,y'⟩ := a' f s
  obtain ⟨z,z'⟩ := a' g u
  refine ⟨{y,z},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro a l h
  have d := sub_ne_zero.mpr (j _ (b l)).symm
  rcases h with h|h
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
      (z' _ l (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right d))))
  have e := sub_right_inj.mp ((div_eq_one_iff_eq d).mp h)
  exact Finset.mem_insert.mpr (.inl (y' _ l e.symm))

public theorem other_roots :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a x : ℂ} {q i : ℕ} {R r : ℝ} {f g},
      0 < R → R ≤ 1 → 0 < r → 3*r ≤ R/2 → 4*r ≤ Marked.windowRadius (R/2) →
      dist x a = r → Pull a R q f → f a = a →
      (∀ z ∈ ball x (r/8), critical q z ≠ 0) →
      (∀ z ∈ ball x (r/8), critical i z ≠ 0) → Pull a R i g →
      (∀ y ∈ ball a R, f y ≠ g y) → dist x (f x) ≤ K * dist x (g x) := by
  obtain ⟨K,l,w⟩ := FewHits.lower 2 16
  refine ⟨K+1,by linarith,?_⟩
  intro a x q i R r f g p v o m t k s h u e g' j
  have b : ball x (2*r) ⊆ ball a R := ball_subset_ball' (by linarith only [p,m,k])
  have x₀ := b (mem_ball_self (by positivity))
  have q₀ := scarce p v m t k s g' j
  have y₀ : Omits (fun z ↦ (g z-z)/(g z-f z)) x (2*(r/16)) := by
    have m : ball x (2*(r/16)) ⊆ ball x (r/8) := ball_subset_ball (by linarith)
    have n : ball x (2*(r/16)) ⊆ ball x (2*r) := ball_subset_ball (by linarith only [o])
    refine ⟨q₀.ana.mono n,?_,?_⟩
    · intro z l
      exact div_ne_zero (sub_ne_zero.mpr fun a ↦ e _ (m l)
        (Marked.first_hit g' (b (n l)) a).hit) (sub_ne_zero.mpr (j _ (b (n l))).symm)
    intro z l y
    have k := sub_right_inj.mp ((div_eq_one_iff_eq
      (sub_ne_zero.mpr (j _ (b (n l))).symm)).mp y)
    exact u _ (m l) (Marked.first_hit s (b (n l)) k.symm).hit
  have J : (g a-a)/(g a-f a) = 1 :=
    (div_eq_one_iff_eq (sub_ne_zero.mpr (j _ (mem_ball_self p)).symm)).mpr (by rw [h])
  have e₀ := w q₀ y₀ (by positivity) (r := r) (by linarith only [o]) (by linarith)
    (mem_closedBall.mpr (by rw [dist_comm,k])) J
  have d' := norm_pos_iff.mpr (sub_ne_zero.mpr (j x x₀).symm)
  rw [norm_div,← mul_div_assoc,le_div_iff₀ d',one_mul,← dist_eq_norm,← dist_eq_norm,
    dist_comm (g x) x] at e₀
  linarith only [e₀,dist_triangle x (g x) (f x)]

public theorem compact_roots :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {a x : ℂ} {q : ℕ} {R r : ℝ} {f},
      0 < R → R ≤ 1 → 0 < r → 3*r ≤ R/2 → 4*r ≤ Marked.windowRadius (R/2) →
      dist x a = r → clear a R q → Pull a R q f → f a = a →
      (∀ z ∈ ball x (r/8), critical q z ≠ 0) →
      ∀ y, (quad x)^[q] y = 0 → y ≠ f x → dist x (f x) ≤ K * dist x y := by
  obtain ⟨K,l,w⟩ := other_roots
  refine ⟨K,l,?_⟩
  intro a x q R r f p v o m t k c s h u y e d
  have b : ball x (2*r) ⊆ ball a R := ball_subset_ball' (by linarith only [p,m,k])
  have x₀ := b (mem_ball_self (by positivity))
  obtain ⟨g,g',z⟩ := Punctures.extend c x₀ le_rfl e
  have j (y) (l : y ∈ ball a R) : f y ≠ g y := fun h ↦
    d (z.symm.trans (g'.unique s c le_rfl l h.symm x₀))
  rw [← z]
  exact w p v o m t k s h u u g' j

end
end MandelbrotArea.Periods.Ramified
