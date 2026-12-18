module

public import MandelbrotArea.JuliaArcs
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separation and order along the least joining continuum

Membership of a given point in a joining continuum is locally
constant as the last endpoint varies away from that point.
This gives antisymmetry and one-to-one mapping of every arc
starting at the critical point.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma local_small (h : Recurrence.Nonrecurrent c)
    (m : x ∈ body c) (u : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝[body c] x, arc c x z ⊆ U := by
  obtain ⟨K,k,l,r,p,a⟩ := h.shrinking.neighborhood u m
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x p)]
    with z hz t using
      (k.span (a _ m (by rwa [dist_self])) (a z hz t)).trans l

public lemma reciprocal_cut (h : Recurrence.Nonrecurrent c)
    (a : x ∈ body c) (b : y ∈ body c) (d : z ∈ body c) (o : v ∉ arc c y z) :
    v ∈ arc c x y ↔ v ∈ arc c x z := by
  constructor
  · intro t
    exact (triangle h a d b t).resolve_right (by rwa [arc_rev])
  · intro t
    exact (triangle h a b d t).resolve_right o

public lemma stable_cut (h : Recurrence.Nonrecurrent c)
    (a : x ∈ body c) (b : y ∈ body c) (o : y ≠ v) :
    ∀ᶠ z in 𝓝[body c] y, v ∈ arc c x y ↔ v ∈ arc c x z := by
  filter_upwards [local_small h b (isClosed_singleton.isOpen_compl.mem_nhds o),
    self_mem_nhdsWithin] with z p q using reciprocal_cut h a b q
      (fun t ↦ p t rfl)

public theorem antisymm (h : Recurrence.Nonrecurrent c)
    (a : x ∈ body c) (b : y ∈ body c) (_d : z ∈ body c)
    (i : y ∈ arc c x z) (j : z ∈ arc c x y) : y = z := by
  by_contra v
  have r (u) (l : u ∈ body c) : y ∈ arc c x u ↔ z ∈ arc c x u :=
    ⟨fun t ↦ (span_piece h a l).span (left _ _ _) t j,
      fun t ↦ (span_piece h a l).span (left _ _ _) t i⟩
  have t (u) (l : u ∈ body c) : ∀ᶠ w in 𝓝[body c] u, y ∈ arc c x u ↔ y ∈ arc c x w := by
    by_cases m : u = y
    · filter_upwards [stable_cut h a l (m ▸ v : u ≠ z),self_mem_nhdsWithin] with w b q
        using (r u l).trans (b.trans (r w q).symm)
    exact stable_cut h a l m
  have q := (whole h).conn.induction₂
    (fun u w ↦ y ∈ arc c x u ↔ y ∈ arc c x w) t
    (fun _ _ _ _ _ _ i j ↦ i.trans j) (fun _ _ _ _ i ↦ i.symm) a b
  have Y := q.mpr (right _ _ _)
  have L : arc c x x ⊆ {x} := (Piece.single a).span rfl rfl
  exact v ((show y = x from L Y).trans (show z = x from L ((r x a).mp Y)).symm)

public lemma avoid_end (h : Recurrence.Nonrecurrent c)
    (b : y ∈ body c) (d : z ∈ arc c x y) (a : x ∈ body c) (v : z ≠ x) :
    x ∉ arc c z y := by
  intro t
  exact v (antisymm h b ((span_piece h a b).sub d) a (by rwa [arc_rev])
    (by rwa [arc_rev]))

public theorem initial (h : Recurrence.Nonrecurrent c)
    (a : y ∈ body c) : InjOn (quad c) (arc c 0 y) := by
  intro x m z t d
  have g := d
  rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at g
  by_cases p : x = 0
  · rcases g with i|i
    · exact i
    · symm
      simpa [p] using i
  have q : z ≠ 0 := fun l ↦ p (by simpa [l] using g)
  have Y := origin h.mem
  have X := (span_piece h Y a).sub m
  have Z := (span_piece h Y a).sub t
  have i : 0 ∉ arc c x z := fun l ↦ (triangle h X a Z l).elim
    (avoid_end h a m Y p) (by rw [arc_rev]; exact avoid_end h a t Y q)
  exact (span_piece h X Z).univalent h i (left _ _ _) (right _ _ _) d

end
end MandelbrotArea.Periods.Renorm.Julia
