module

public import MandelbrotArea.CrossingDisks
public import MandelbrotArea.PoleCharge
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Packing the quick crossings at a single scale

At most (8 L)² distinct regions can have chains crossing an annulus
at this scale in at most L steps. The bound is independent of radius.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

open MeasureTheory

public lemma Distinct.disjoint {G : ι → ℂ} (h : Distinct D G) (i j : ι) (e : i ≠ j) :
    Disjoint (connectedComponentIn D (G i)) (connectedComponentIn D (G j)) := by
  apply disjoint_left.mpr
  intro x a b
  have d := (connectedComponentIn_eq a).trans (connectedComponentIn_eq b).symm
  refine h i j e _ (connectedComponentIn_subset D (G i)) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,a⟩)) ?_
  rw [d]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,b⟩)

public theorem pack {G : ι → ℂ} (h : Distinct D G) (s : Finset ι) (v : 0 < r)
    (b : 0 < L) (m : ∀ i ∈ s, ∃ z, ball z (r/(4*L)) ⊆
      connectedComponentIn D (G i) ∩ ball p (2*r)) : s.card ≤ (8*L)^2 := by
  classical
  choose! x a using m
  let d := r/(4*L)
  let U := fun i ↦ ball (x i) d
  have u : (s : Set ι).PairwiseDisjoint U :=
    fun i t j w l ↦ (h.disjoint _ _ l).mono
      ((a _ t).trans inter_subset_left) ((a _ w).trans inter_subset_left)
  have k : (⋃ i ∈ s, U i) ⊆ ball p (2*r) :=
    iUnion₂_subset fun i l ↦ (a i l).trans inter_subset_right
  have g := measureReal_mono (μ:=volume) k measure_ball_lt_top.ne
  have e : 0 < d := by unfold d; positivity
  rw [measureReal_biUnion_finset u (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),SummableOrbit.area p (by positivity)] at g
  have T : ∀ i, volume.real (U i) = d^2*π := fun i ↦ SummableOrbit.area (x i) e.le
  simp only [T,Finset.sum_const,nsmul_eq_mul] at g
  have l : (s.card:ℝ) ≤ (8*(L:ℝ))^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < d^2*π)
    refine g.trans_eq ?_
    unfold d
    field_simp
    ring
  exact_mod_cast l

variable {F : ι → ℕ → ℂ}

public theorem quick [Fintype ι] (h : ∀ i, Track c p R N n (F i))
    (t : ball p R \ body c ⊆ D) (j : ∀ i, F i 0 ∈ D)
    (u : Distinct D (fun i ↦ F i 0)) (l : k < N) (b : 0 < L) (a : 0 < R) :
    (Finset.univ.filter (fun i ↦ (h i).count k ≤ L)).card ≤ (8*L)^2 := by
  apply pack (p:=p) u _ (positive a k) b
  intro i e
  exact (h i).disk t (j i) l b (Finset.mem_filter.mp e).2

end
end MandelbrotArea.Periods.Renorm.Separation
