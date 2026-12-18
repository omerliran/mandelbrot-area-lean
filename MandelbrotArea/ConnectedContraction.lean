module

public import MandelbrotArea.StrictImage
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Contraction on a compact connected invariant set

A derivative bound on a neighborhood controls oscillation over the
whole continuum. This extends the strict image argument from convex
cores to connected compact subsets with no regularity assumptions.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

@[expose] public def Span (K : Set ℂ) (x y : ℂ) (r : ℝ) :=
  0 < r ∧ ∀ f : ℂ → ℂ, ∀ a : ℝ, 0 ≤ a → (∀ z ∈ K, DifferentiableAt ℂ f z) →
    (∀ z ∈ K, ‖deriv f z‖ ≤ a) → dist (f x) (f y) ≤ r*a

public lemma Span.symm (u : Span K x y r) : Span K y x r :=
  ⟨u.1,fun f a p h t ↦ (dist_comm _ _).trans_le (u.2 f a p h t)⟩

public lemma Span.add (u : Span K x y r) (v : Span K y z R) : Span K x z (r+R) := by
  refine ⟨add_pos u.1 v.1,fun f a p h t ↦ ?_⟩
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (u.2 f a p h t) (v.2 f a p h t))

public lemma Span.mono (u : Span K x y r) (b : r ≤ R) : Span K x y R :=
  ⟨u.1.trans_le b,fun f a p h t ↦ (u.2 f a p h t).trans (mul_le_mul_of_nonneg_right b p)⟩

public lemma near_span (a : x ∈ interior K) :
    ∃ r : ℝ, ∀ᶠ y in 𝓝 x, Span K x y r := by
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp a)
  refine ⟨r,?_⟩
  filter_upwards [ball_mem_nhds x p] with y m
  refine ⟨p,fun f a v h u ↦ ?_⟩
  have l := (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun _ t ↦ h _ (b t)) (fun z t ↦ u _ (b t)) m (mem_ball_self p)
  rw [← dist_eq_norm,← dist_eq_norm,dist_comm x y] at l
  rw [mul_comm]
  exact l.trans (mul_le_mul_of_nonneg_left (mem_ball.mp m).le v)

public theorem span (p : IsPreconnected X) (k : IsCompact X) (s : X ⊆ interior K)
    (e : x ∈ X) : ∃ r : ℝ, ∀ y ∈ X, Span K x y r := by
  have u (y) (m : y ∈ X) : ∃ r : ℝ, Span K x y r := by
    refine p.induction₂' (fun a b ↦ ∃ r : ℝ, Span K a b r) ?_ ?_ e m
    · intro a v
      obtain ⟨r,b⟩ := near_span (s v)
      filter_upwards [mem_nhdsWithin_of_mem_nhds b] with y j using ⟨⟨_,j⟩,⟨_,j.symm⟩⟩
    rintro _ _ _ _ _ _ ⟨a,b⟩ ⟨c,d⟩
    exact ⟨_,b.add d⟩
  apply k.induction_on (p:=fun S ↦ ∃ r : ℝ, ∀ y ∈ S, Span K x y r)
  · exact ⟨1,fun _ z ↦ z.elim⟩
  · rintro B C l ⟨r,d⟩
    exact ⟨_,fun z a ↦ d z (l a)⟩
  · rintro B C ⟨r,a⟩ ⟨R,b⟩
    exact ⟨max r R,fun y m ↦ m.elim (fun j ↦ (a _ j).mono (le_max_left _ _))
      (fun j ↦ (b _ j).mono (le_max_right _ _))⟩
  intro y j
  obtain ⟨r,d⟩ := u y j
  obtain ⟨R,v⟩ := near_span (s j)
  exact ⟨{z | Span K y z R},mem_nhdsWithin_of_mem_nhds v,r+R,fun _ w ↦ d.add w⟩

public theorem contract (h : StrictImage D K g R) (k : IsCompact X)
    (p : IsPreconnected X) (b : X ⊆ interior K) (s : SurjOn g X X) : X.Subsingleton := by
  intro x e y j
  by_contra v
  obtain ⟨r,d⟩ := span p k b e
  have a := dist_pos.mpr v
  have q := (d _ e).1
  let A := dist x y/(4*r)
  have t : 0 < A := by unfold A; positivity
  obtain ⟨n,u⟩ := h.contracts t
  have o (z) (w : z ∈ X) : dist (g^[n] x) (g^[n] z) ≤ r*A :=
    (d _ w).2 _ _ t.le (fun _ l ↦ (h.hol.iterate h.self n).differentiableAt
      (h.op.mem_nhds (h.sub l))) (fun _ l ↦ (u _ l).le)
  obtain ⟨z,l,rfl'⟩ := s.iterate n e
  obtain ⟨w,m,H⟩ := s.iterate n j
  have f := o z l
  have G := o w m
  rw [rfl',dist_comm] at f
  rw [H] at G
  have y' : r*A = dist x y/4 := by unfold A; field_simp
  linarith [dist_triangle x (g^[n] x) y]

end
end MandelbrotArea.Periods.Renorm.Envelope
