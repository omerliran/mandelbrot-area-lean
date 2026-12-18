module

public import MandelbrotArea.RamifiedCriterion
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
# An obstruction on a small disk forces competing critical relations or gives the coverage test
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

@[expose] public def Compete (c : ℂ) (n : ℕ) (R : ℝ) :=
  ∃ (x y : ℂ) (i j : ℕ), x ∈ ball c R ∧ y ∈ ball c R ∧ i < n ∧ j < n ∧
    critical i x = 0 ∧ critical j y = 0 ∧ (x ≠ y ∨ i ≠ j)

public lemma collision_large (p : 0 < R) (v : R ≤ r)
    (s : Route.Collision c z n R) (e : (quad c)^[n] z = 0) : Route.Collision c z n r := by
  rcases Route.continue_or_collide (p.trans_le v) e with ⟨f,h,k⟩|b
  · exact (s.blocks p (Route.restrict h (ball_subset_ball v)) k).elim
  exact b

public lemma collision_center (s : Route.Collision c z n R) :
    ∃ a ∈ ball c R, ∃ i < n, FirstHit a i := by
  obtain ⟨j,i,f,a,l,w,h,_,u,q⟩ := s
  exact ⟨a,u,i,by omega,Marked.first_hit h u q⟩

public theorem competing (p : 0 < R) (s : Route.Collision c z n R)
    (e : (quad c)^[n] z = 0) : Contact c z n ∨ Compete c n (65*R) := by
  by_cases v : Compete c n (65*R)
  · exact .inr v
  left
  have l : R ≤ 65*R := by linarith
  obtain ⟨y,t,i,u,k⟩ := collision_center s
  have o (x) (m : x ∈ ball c (65*R)) (j) (b : j < n) (e : critical j x = 0) :
      x = y ∧ j = i := by
    by_contra! d
    apply v
    exact ⟨x,y,j,i,m,ball_subset_ball l t,b,u,e,k.hit,or_iff_not_imp_left.mpr
      (fun f ↦ d (not_ne_iff.mp f))⟩
  obtain ⟨j,q,f,a,h,b,r,w,d,g⟩ := collision_large p l s e
  obtain ⟨rfl,rfl⟩ := o a d q (by omega) (Marked.first_hit r d g).hit
  have y : dist a c < R := mem_ball.mp t
  have m : ball a (64*R) ⊆ ball c (65*R) := ball_subset_ball' (by linarith)
  refine ⟨a,64*R,q,j-1,f,by omega,by positivity,by rw [dist_comm]; linarith,
    ⟨Route.restrict r m,g,?_⟩,by rwa [Nat.sub_add_cancel h]⟩
  intro x j' i v e
  have t := r.ends x (m j')
  rw [e,stage] at t
  obtain ⟨d,b⟩ := o x (m j') _ (by omega) t
  exact ⟨by omega,d.symm⟩

public theorem crowded (r : c ∉ attracting) (k : ¬Ample c) (α : 0 < A) (β : 1 ≤ B) :
    ∀ᶠ n in atTop, ∀ z, Slow c z n A B → ∀ R : ℝ, 0 < R →
      (¬∃ f, Pull c R n f ∧ f c = z) → Compete c n (65*R) := by
  have v : ∀ᶠ n in atTop, ¬∃ z, Slow c z n A B ∧ Contact c z n :=
    not_frequently.mp fun h ↦ k (criterion r α β h)
  filter_upwards [v] with n v z h R p u
  exact (competing p (by exact not_not.mp (mt (Route.continues_iff p h.1).mpr u)) h.1).resolve_left
    (fun b ↦ v ⟨z,h,b⟩)

end
end MandelbrotArea.Periods.Ramified
