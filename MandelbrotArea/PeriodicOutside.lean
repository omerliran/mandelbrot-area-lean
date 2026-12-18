module

public import MandelbrotArea.PeriodicLocal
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The entire fixed point sum outside any postcritical neighborhood is finite
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

open scoped Classical

public lemma mass_cover {ι : Type*} {I : Finset ι} {W : ι → Set ℂ}
    (h : ∀ z ∈ fixed c n, z ∈ S → z ∈ ⋃ i ∈ I, W i) :
    localMass c S n ≤ ∑ i ∈ I, localMass c (W i) n := by
  simp only [localMass, Finset.sum_filter]
  rw [Finset.sum_comm (s:=I)]
  refine Finset.sum_le_sum ?_
  intro z m
  split_ifs with v
  · obtain ⟨i,d,t⟩ := mem_iUnion₂.mp (h z m v)
    apply le_trans _ (Finset.single_le_sum (fun j _ ↦ ?_) d)
    · rw [ite_eq_left t]
    · split_ifs <;> positivity
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

public theorem mass_compact (s : c ∈ M) (h : Repelling c)
    (k : IsCompact S) (v : Disjoint S (orbitSet c)) :
    Summable (localMass c S) := by
  let A := S ∩ frontier (body c)
  have a : IsCompact A := k.inter_right isClosed_frontier
  have e (x : A) : ∃ r : ℝ, 0 < r ∧ Summable (localMass c (ball x.val r)) :=
    nearby_mass s (Set.disjoint_left.mp v x.property.1) x.property.2.2
  choose r p u using e
  let W (x : A) := ball x.val (r x)
  obtain ⟨I,d⟩ := a.elim_finite_subcover W (fun _ ↦ isOpen_ball) (fun x m ↦
    mem_iUnion.mpr ⟨⟨x,m⟩,mem_ball_self (p _)⟩)
  have o := summable_sum (s:=I) (f:=fun x ↦ localMass c (W x)) (fun x _ ↦ u x)
  refine Summable.of_norm_bounded_eventually_nat o ?_
  filter_upwards [eventually_gt_atTop 0] with n b
  rw [Real.norm_of_nonneg (local_nn _ _ _)]
  exact mass_cover (fun _ t g ↦ d ⟨g,fixed_boundary s h b t⟩)

public lemma mass_le (e : ∀ z ∈ fixed c n, z ∈ S → z ∈ T) : localMass c S n ≤ localMass c T n := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
  intro z m
  obtain ⟨d,g⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨d,e z d g⟩

public theorem mass_outside (s : c ∈ M) (h : Repelling c) (o : IsOpen U) (e : orbitSet c ⊆ U) :
    Summable (localMass c Uᶜ) := by
  let K := body c ∩ Uᶜ
  have v : Disjoint K (orbitSet c) := Set.disjoint_left.mpr fun _ t m ↦ t.2 (e m)
  have u := mass_compact s h ((body_compact s).inter_right o.isClosed_compl) v
  refine Summable.of_norm_bounded_eventually_nat u ?_
  filter_upwards [eventually_gt_atTop 0] with n b
  rw [Real.norm_of_nonneg (local_nn _ _ _)]
  apply mass_le
  intro z d g
  have p := (body_compact s).isClosed.frontier_subset (fixed_boundary s h b d)
  exact ⟨p,g⟩

end
end MandelbrotArea.Periods.Susceptibility
