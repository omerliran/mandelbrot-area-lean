module

public import MandelbrotArea.TwoDisks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two estimates on a connected pullback

Comparison to an omitted point controls repeated encounters with
the critical orbit. Large derivatives at every preimage of one test
value separately give small Euclidean diameter.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

public lemma two_sets {F : ℂ → ℂ → Prop} (p : IsPreconnected S)
    (l : S ⊆ A ∪ D) (a : IsClosed A) (d : IsClosed D)
    (j : ∀ x ∈ A, ∀ y ∈ A, F x y) (h : ∀ x ∈ D, ∀ y ∈ D, F x y)
    (m : x ∈ S) (n : y ∈ S) : ∃ z, F x z ∧ F z y := by
  rcases l m with u|u <;> rcases l n with v|v
  · exact ⟨x,j x u x u,j x u y v⟩
  · obtain ⟨z,_,w,t⟩ := isPreconnected_closed_iff.mp p _ _ a d l ⟨x,m,u⟩ ⟨y,n,v⟩
    exact ⟨z,j _ u _ w,h _ t _ v⟩
  · obtain ⟨z,_,w,t⟩ := isPreconnected_closed_iff.mp p _ _ a d l ⟨y,n,v⟩ ⟨x,m,u⟩
    exact ⟨z,h _ u _ t,j _ w _ v⟩
  exact ⟨x,h x u x u,h x u y v⟩

namespace Cover

variable (s : Cover c y n r g)
include s

public lemma pieces {F : ℂ → ℂ → Prop} (m : t ∈ ball y (r/4096)) (p : IsPreconnected S)
    (l : MapsTo ((quad c)^[n]) S (ball y (r/4096))) (b : (S ∩ (g '' disk)).Nonempty)
    (a : ∀ u ∈ disk, (quad c)^[n] (g u) = t →
      ∀ x ∈ g '' cap u, ∀ z ∈ g '' cap u, F x z)
    (j : x ∈ S) (k : z ∈ S) : ∃ w, F x w ∧ F w z := by
  obtain ⟨u,d,v,h,e,f,o⟩ := s.small m p l b
  rw [image_union] at o
  have c (u : ℂ) (r : u ∈ disk) := ((cap_compact r).image_of_continuousOn
    (s.ana.continuousOn.mono (cap_sub r))).isClosed
  exact two_sets p o (c _ d) (c _ h) (a _ d e) (a _ h f) j k

public theorem compare (p : IsPreconnected S)
    (l : MapsTo ((quad c)^[n]) S (ball y (r/4096))) (d : (S ∩ (g '' disk)).Nonempty)
    (e : b ∉ g '' disk) (j : x ∈ S) (k : z ∈ S) : dist x b ≤ 9*dist z b := by
  have a (w : ℂ) (h : w ∈ disk) (_ : (quad c)^[n] (g w) = y) :
      ∀ x ∈ g '' cap w, ∀ z ∈ g '' cap w, dist x b ≤ 3*dist z b := by
    rintro _ ⟨x,m,rfl⟩ _ ⟨z,t,rfl⟩
    have v (x) (u : x ∈ cap w) :=
      relative s.ana s.inj h (cap_sub h u) (in_cap h u) e
    linarith [v _ m,v _ t,dist_triangle (g x) (g w) b,dist_triangle (g w) (g z) b,
      dist_comm (g w) (g z)]
  obtain ⟨v,u,w⟩ := s.pieces (F:=fun x z ↦ dist x b ≤ 3*dist z b)
    (mem_ball_self (by have := s.pos; positivity)) p l d a j k
  linarith

public lemma factor (a : u ∈ disk) :
    ‖mulAt c (g u) n‖ * ‖deriv (g ∘ mobius u) 0‖ ≤ 2*r := by
  let f := g ∘ mobius u
  have h := (turn s.ana s.inj a).1
  have v : DifferentiableOn ℂ ((quad c)^[n] ∘ f) disk := fun w t ↦
    ((entire c n).differentiableAt.comp w (h w t).differentiableAt).differentiableWithinAt
  have d : MapsTo ((quad c)^[n] ∘ f) disk (closedBall y r) :=
    fun _ t ↦ ball_subset_closedBall (s.target (mapsTo_mobius (mem_ball_zero_iff.mp a) t))
  have D : MapsTo ((quad c)^[n] ∘ f) disk (closedBall (((quad c)^[n] ∘ f) 0) (2*r)) := by
    intro z t
    apply mem_closedBall.mpr
    exact (dist_triangle_right _ _ y).trans ((add_le_add (mem_closedBall.mp (d t))
      (mem_closedBall.mp (d Charts.center_mem))).trans (by linarith))
  have b := Complex.norm_deriv_le_div_of_mapsTo_ball v D one_pos
  rw [deriv_comp _ (entire c n).differentiableAt (h _ Charts.center_mem).differentiableAt,
    (state _ _ _).2.deriv,norm_mul,div_one,comp_apply,mobius_zero] at b
  exact b

public theorem diameter (m : t ∈ ball y (r/4096)) (p : IsPreconnected S)
    (l : MapsTo ((quad c)^[n]) S (ball y (r/4096))) (b : (S ∩ (g '' disk)).Nonempty)
    (d : 0 < ε) (h : ∀ w, (quad c)^[n] w = t → 2*r/ε < ‖mulAt c w n‖)
    (j : x ∈ S) (k : z ∈ S) : dist x z < ε := by
  have a (w) (v : w ∈ disk) (e : (quad c)^[n] (g w) = t) :
      ∀ x ∈ g '' cap w, ∀ z ∈ g '' cap w, dist x z < ε/4 := by
    have q := (div_lt_iff₀ d).mp (h (g w) e)
    have t := s.factor v
    have l := lt_of_mul_lt_mul_left (t.trans_lt q) (norm_nonneg _)
    rintro _ ⟨x,m,rfl⟩ _ ⟨z,k,rfl⟩
    have f (x) (u : x ∈ cap w) :=
      ninth s.ana s.inj v (cap_sub v u) (in_cap v u)
    linarith [f _ m,f _ k,dist_triangle_right (g x) (g z) (g w)]
  obtain ⟨w,u,v⟩ := s.pieces (F:=fun x z ↦ dist x z < ε/4) m p l b a j k
  linarith [dist_triangle x w z]

end Cover

end
end MandelbrotArea.Periods.Renorm.Recurrence
