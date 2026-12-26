module

public import MandelbrotArea.StationaryUniform
import MandelbrotArea.PhysicalGrowth
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A nearest neighbor at the smallest mark

Transport the nearby pair furnished by failed doubling to the smallest
frame. Uniform growth of the intervening iterate bounds the transported
distance. Minimize over all other marks at this destination.
-/

open Set Function Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary.Sample

/-- Forward iteration rotates the labels modulo the period. -/
public lemma rotate (S : Sample) {i : ℕ} (_hi : i < S.p) (j : ℕ) :
    (quad S.c)^[j] (S.X i) = S.X ((i+j)%S.p) := by
  have per : IsPeriodicPt (quad S.c) S.p S.z := S.e.1
  unfold X point
  rw [← iterate_add_apply,Nat.add_comm,per.iterate_mod_apply]

/-- Univalence of the full return implies univalence of every prefix. -/
public lemma inj_prefix (S : Sample) {U : Set ℂ} {a : ℕ} (u : InjOn S.F U) (ha : a ≤ S.p) :
    InjOn ((quad S.c)^[a]) U := by
  intro x hx y hy same
  have t := congrArg ((quad S.c)^[S.p-a]) same
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel ha] at t
  exact u hx hy t

/-- Some other mark is within sixteen units of the smallest mark. -/
private lemma nearby_min (S : Sample)
    (all : ∀ k < S.p, InjOn S.F (ball (S.X k) (64 * S.r k))) :
    ∃ j < S.p, S.X S.h ≠ S.X j ∧ dist (S.X S.h) (S.X j) ≤ 16 * S.r S.h := by
  obtain ⟨i,hi,j,hj,ne,near⟩ := S.neighbor fun k hk ↦
    (all k hk).mono (ball_subset_ball
      (mul_le_mul_of_nonneg_right (by norm_num) (S.rp hk).le))
  let a := (S.h + S.p - i) % S.p
  have ha : a < S.p := Nat.mod_lt _ S.pos
  have hit : (i + a) % S.p = S.h := by
    unfold a
    rw [Nat.add_mod_mod,Nat.add_sub_of_le (by omega : i ≤ S.h + S.p),
      Nat.add_mod_right,Nat.mod_eq_of_lt S.hh]
  have u := S.inj_prefix (all i hi) ha.le
  have p := S.rp hi
  have dn : S.X i ≠ S.X j :=
    dist_pos.mp (p.trans_le ((S.fr i hi).2.1 j hj ne))
  rw [dist_comm] at near
  have ij : S.X j ∈ ball (S.X i) (64*S.r i) := mem_ball.mpr (by linarith only [near,p])
  have t := Renorm.Visits.physical_growth
    ((Renorm.iterate_entire S.c a).mono (subset_univ _)) u
    (show 8*dist (S.X j) (S.X i) < 64*S.r i by linarith only [near,p])
  have slope : deriv ((quad S.c)^[a]) (S.X i) = mulAt S.c (S.X i) a := (state _ _ _).2.deriv
  have scale := (ratios S.e S.pos S.lo.le S.s S.fr hi (show a ≤ 2*S.p by omega)).2
  rw [hit] at scale
  have bound : ‖mulAt S.c (S.X i) a‖ * S.r i ≤ 4 * S.r S.h :=
    scale.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) S.hi 2).trans_eq (by norm_num)) (S.rp S.hh).le)
  refine ⟨(j+a)%S.p,Nat.mod_lt _ S.pos,?_⟩
  have dest := S.rotate hi a
  rw [hit] at dest
  rw [← dest,← S.rotate hj a]
  constructor
  · exact fun same ↦ dn (u (mem_ball_self (by positivity)) ij same)
  rw [dist_comm]
  apply t.1.trans
  rw [slope]
  linarith only [bound,mul_le_mul_of_nonneg_right near.le (norm_nonneg (mulAt S.c (S.X i) a))]

/-- A closest distinct mark determines a normalization with uniformly
bounded scale relative to the smallest frame. -/
public theorem nearest (S : Sample)
    (all : ∀ k < S.p, InjOn S.F (ball (S.X k) (64 * S.r k))) :
    ∃ j < S.p, S.X S.h ≠ S.X j ∧ dist (S.X S.h) (S.X j) ≤ 16 * S.r S.h ∧
      ∀ k < S.p, S.X k ≠ S.X S.h → dist (S.X S.h) (S.X j) ≤ dist (S.X S.h) (S.X k) := by
  obtain ⟨i,hi,ne,near⟩ := S.nearby_min all
  let A := (Finset.range S.p).filter fun j ↦ S.X j ≠ S.X S.h
  have m : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,ne.symm⟩
  obtain ⟨j,hj,l⟩ := Finset.exists_min_image A (fun j ↦ dist (S.X S.h) (S.X j)) ⟨i,m⟩
  obtain ⟨v,n⟩ := Finset.mem_filter.mp hj
  exact ⟨j,Finset.mem_range.mp v,n.symm,(l _ m).trans near,
    fun k hk q ↦ l _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,q⟩)⟩

end MandelbrotArea.Periods.Stationary.Sample
