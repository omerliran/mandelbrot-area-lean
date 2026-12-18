module

public import MandelbrotArea.PackingCorners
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Ordered families of disks with marked omitted points
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


namespace Packing

variable {I J : Finset ℕ}

variable {F : ℕ → ℂ → ℂ} {P : ℕ → ℂ} {W : ℕ → ℝ}
variable {L : ℕ → Index} {A : Index}

@[expose] public def gap (F : ℕ → ℂ → ℂ) (P : ℕ → ℂ) (i : ℕ) := dist (F i 0) (P i)

/-- Each image omits the earlier centers. The extra omitted point can
be taken to be the closest of those centers and one fixed point. -/
public structure Patch (I : Finset ℕ) (F : ℕ → ℂ → ℂ) (P : ℕ → ℂ) (W : ℕ → ℝ)
    (c : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  sheet : ∀ i ∈ I, Sheet (F i)
  mark : ∀ i ∈ I, P i ∉ F i '' ball 0 1
  avoids : ∀ i ∈ I, ∀ j ∈ I, j < i → F j 0 ∉ F i '' ball 0 1
  nearest : ∀ i ∈ I, ∀ j ∈ I, j < i → gap F P i ≤ dist (F i 0) (F j 0)
  inside : ∀ i ∈ I, F i 0 ∈ squares c R
  short : ∀ i ∈ I, gap F P i ≤ 2*R
  nn : ∀ i ∈ I, 0 ≤ W i
  reaches : ∀ i ∈ I, Reaches (F i) (P i) R (W i)

@[expose] public def Split (I : Finset ℕ) (F : ℕ → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (L : ℕ → Index) := ∀ i ∈ I, F i 0 ∈ squares (part c R (L i)) (R/64)

@[expose] public def group (I : Finset ℕ) (L : ℕ → Index) (A : Index) :=
  I.filter fun i ↦ L i = A

@[expose] public def fine (F : ℕ → ℂ → ℂ) (P : ℕ → ℂ) (R : ℝ) (I : Finset ℕ) :=
  I.filter fun i ↦ gap F P i ≤ 2*(R/64)

public lemma group_disjoint (I : Finset ℕ) (L : ℕ → Index) :
    Pairwise fun a b ↦ Disjoint (group I L a) (group I L b) := by
  intro a b v
  exact Finset.disjoint_left.mpr fun _ i j ↦
    v ((Finset.mem_filter.mp i).2.symm.trans (Finset.mem_filter.mp j).2)

public lemma Split.sub {A : Index} (d : Split I F c R L) (m : i ∈ group I L A) :
    F i 0 ∈ squares (part c R A) (R/64) := by
  obtain ⟨t,rfl⟩ := Finset.mem_filter.mp m
  exact d i t

namespace Patch
variable (h : Patch I F P W c R)
include h

public lemma gap_pos (m : i ∈ I) : 0 < gap F P i :=
  dist_pos.mpr (Sheet.no_point (h.mark _ m) (by simp))

public lemma weight (m : i ∈ I) : W i ≤ 2*R :=
  ((h.reaches _ m).bound (h.sheet _ m) (h.mark _ m)).trans (h.short _ m)

public lemma divide : ∃ L, Split I F c R L := by
  have t (i) : ∃ j, i ∈ I → F i 0 ∈ squares (part c R j) (R/64) := by
    by_cases l : i ∈ I
    · obtain ⟨j,b⟩ := subdivide h.pos (h.inside _ l)
      exact ⟨j,fun _ ↦ b⟩
    exact ⟨0,fun q ↦ (l q).elim⟩
  exact Classical.axiomOfChoice t

public lemma sparse (d : Split I F c R L) (A : Index) :
    ((group I L A).filter fun i ↦ ¬gap F P i ≤ 2*(R/64)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i u j v
  obtain ⟨a,p⟩ := Finset.mem_filter.mp u
  obtain ⟨b,q⟩ := Finset.mem_filter.mp v
  have l := (Finset.mem_filter.mp a).1
  have r := (Finset.mem_filter.mp b).1
  rcases lt_trichotomy i j with e|e|e
  · exact (q (by linarith [h.nearest _ r _ l e,small_diam (d.sub b) (d.sub a),h.pos])).elim
  · exact e
  exact (p (by linarith [h.nearest _ l _ r e,small_diam (d.sub a) (d.sub b),h.pos])).elim

public lemma next (d : Split I F c R L) (A : Index) :
    Patch (fine F P R (group I L A)) F P W (part c R A) (R/64) := by
  have q : fine F P R (group I L A) ⊆ group I L A := Finset.filter_subset _ _
  have b := q.trans (show group I L A ⊆ I from Finset.filter_subset _ _)
  exact ⟨by linarith [h.pos],fun i l ↦ h.sheet _ (b l),fun i l ↦ h.mark _ (b l),
    fun i l j k ↦ h.avoids _ (b l) _ (b k),fun i l j k ↦ h.nearest _ (b l) _ (b k),
    fun _ l ↦ d.sub (q l),fun _ l ↦ (Finset.mem_filter.mp l).2,fun _ l ↦ h.nn _ (b l),
    fun i l ↦ (h.reaches _ (b l)).shrink (by linarith [h.pos])⟩

end Patch

end Packing

end
end MandelbrotArea.Univalent
