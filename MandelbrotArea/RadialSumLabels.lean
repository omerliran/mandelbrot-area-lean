module

public import MandelbrotArea.RadialSumDetect
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counting exact-period cells by finite polynomial root tests
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Polynomial

@[expose] public def hit (p : ℕ) (c : ℂ) :=
  0 < p ∧ ∃ z ∈ (periodPoly c p).roots, ‖(orbit c z p).2‖ < 1

public lemma eval_period_poly (c z : ℂ) (p : ℕ) :
    (periodPoly c p).IsRoot z ↔ (orbit c z p).1 = z := by
  have t (n : ℕ) : (iteratePoly c n).eval z = (orbit c z n).1 := by
    induction n with
    | zero => rw [iteratePoly,eval_X]; rfl
    | succ n ih => rw [iteratePoly,eval_add,eval_pow,eval_C,ih,orbit,quad]
  rw [Polynomial.IsRoot.def,periodPoly,eval_sub,eval_X,t,sub_eq_zero]

public lemma hit_iff : hit p c ↔ c ∈ test p := by
  constructor
  · rintro ⟨_,z,y,u⟩
    exact ⟨z,(eval_period_poly c z p).mp (mem_roots'.mp y).2,u⟩
  · intro e
    have h := (mem_test.mp e).choose_spec.pos
    obtain ⟨z,d,k⟩ := e
    exact ⟨h,z,(mem_roots (monic_period c h).ne_zero).mpr
      ((eval_period_poly c z p).mpr d),k⟩

@[expose] public def label (p : ℕ) (c : ℂ) :=
  hit p c ∧ ∀ j ∈ Finset.range p, ¬hit j c

public lemma label_iff : label p c ↔ c ∈ layer p := by
  simp only [label,hit_iff,mem_layer,Finset.mem_range]

open scoped Classical

@[expose] public def certified (p n : ℕ) := (indices n).filter (clearOf p n)

@[expose] public def green (p n : ℕ) := (certified p n).filter (fun i ↦ label p (corner n i))

@[expose] public def red (p n : ℕ) := (certified p n).filter (fun i ↦ ¬label p (corner n i))

public lemma green_inside (h : 0 < p) (n : ℕ) : region n (green p n) ⊆ layer p := by
  intro c e
  obtain ⟨i,u,v⟩ := mem_iUnion₂.mp e
  obtain ⟨t,w⟩ := Finset.mem_filter.mp u
  exact (clear_label h (Finset.mem_filter.mp t).2 v).mpr (label_iff.mp w)

public lemma red_outside (h : 0 < p) (n : ℕ) :
    region n (red p n) ⊆ square \ layer p := by
  intro c e
  obtain ⟨i,u,v⟩ := mem_iUnion₂.mp e
  obtain ⟨t,w⟩ := Finset.mem_filter.mp u
  obtain ⟨l,k⟩ := Finset.mem_filter.mp t
  exact ⟨cell_in_square l v,fun j ↦ w (label_iff.mpr ((clear_label h k v).mp j))⟩

public lemma certified_inside (h : 0 < p) (n : ℕ) :
    region n (certified p n) ⊆ square \ Periods.level p 1 := by
  intro c e
  obtain ⟨i,u,v⟩ := mem_iUnion₂.mp e
  obtain ⟨t,w⟩ := Finset.mem_filter.mp u
  exact ⟨cell_in_square t v,clear_ball h w c (by
    rw [mem_closedBall,dist_eq_norm]; exact cell_radius v)⟩

public lemma certified_limit (h : 0 < p) :
    Tendsto (fun n ↦ (↑(certified p n).card:ℝ) * mesh n ^ 2) atTop (𝓝 36) := by
  have t (c : ℂ) (a : c ∈ square \ Periods.level p 1) :
      ∀ᶠ n in atTop, c ∈ region n (certified p n) := by
    choose F e v using cover_cells a.1
    filter_upwards [eventually_clear a.2 v] with n u
    exact mem_iUnion₂.mpr ⟨F n,Finset.mem_filter.mpr ⟨e n,u⟩,v n⟩
  have l := counted_area sdiff_subset (certified p) (certified_inside h) t
  have i : Periods.level p 1 ⊆ square := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    intro c e
    have u : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
    exact M_square (u.frontier_subset (NeutralCycle.boundary
      (show c ∈ neutral from mem_iUnion.mpr ⟨m,e⟩)))
  rw [measureReal_sdiff i (measurable_level _ _) square_finite,measureReal_def,square_volume,
    measureReal_def,level_null h zero_lt_one le_rfl] at l
  simpa using l

@[expose] public def lower (p n : ℕ) := (↑(green p n).card:ℝ) * mesh n ^ 2
@[expose] public def deficit (p n : ℕ) := 36 - (↑(certified p n).card:ℝ) * mesh n ^ 2

public theorem enclose (h : 0 < p) (n : ℕ) :
    area p - lower p n ∈ Icc 0 (deficit p n) := by
  have y : layer p ⊆ square := fun _ u ↦ M_square (test_subset p (mem_layer.mp u).1)
  have v := measureReal_mono (green_inside h n) (measure_ne_top_of_subset y square_finite)
  have w := measureReal_mono (red_outside h n)
    (measure_ne_top_of_subset sdiff_subset square_finite)
  rw [region_area] at v
  rw [region_area,measureReal_sdiff y (layer_measurable p) square_finite] at w
  have t : volume.real square = 36 := by rw [measureReal_def,square_volume]; norm_num
  rw [t] at w
  have a : (green p n).card + (red p n).card = (certified p n).card :=
    Finset.card_filter_add_card_filter_not (fun i ↦ label p (corner n i))
  rw [area,lower,deficit,← a,Nat.cast_add]
  exact ⟨sub_nonneg.mpr v,by linarith⟩

public lemma deficit_limit (h : 0 < p) : Tendsto (deficit p) atTop (𝓝 0) := by
  have u := (certified_limit h).const_sub 36
  rw [sub_self] at u
  exact u

end
end MandelbrotArea.Periods.RadialSum
