module

public import MandelbrotArea.RunRefinement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Coverage for sequences of nonuniformly expanding complex returns

The hypotheses use one orbit. In particular, infinite primitive
renormalizability is a conclusion. We obtain a component at every
listed period with a constant independent of the sequence.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace BlockData

public structure Successive (c : ℂ) (q m : ℕ → ℕ) : Prop where
  base : q 0 = 1
  next : ∀ j, q (j+1) = q j * (m j + 1)
  test : ∀ j, Check c (q j) (m j)

/-- Windows constructed inductively at the same parameter. -/
public structure Realization (c : ℂ) (q m : ℕ → ℕ) (W : ℕ → Window) : Prop where
  good : ∀ j, (W j).Good
  param : ∀ j, c ∈ (W j).box
  period : ∀ j, (W j).q = q j
  refinement : ∀ j, Refinement c (W j) (W (j+1)) (m j)

variable {c : ℂ} {q m : ℕ → ℕ} {W : ℕ → Window}

public lemma Successive.start (h : Successive c q m) : c ∈ Window.unit.box := by
  have a := (h.test 0).bounded _ (h.test 0).pos
  rw [h.base] at a
  have v : ‖c‖ ≤ 5/2 := by simpa [mark,dyn,orbit,quad] using a
  exact ⟨c,mem_closedBall_zero_iff.mpr (by linarith),by simp [Window.param,Window.unit]⟩

public theorem Successive.realize (h : Successive c q m) : ∃ W, Realization c q m W := by
  let S (j : ℕ) := {U : Window // U.Good ∧ c ∈ U.box ∧ U.q = q j}
  have e (j : ℕ) (Y : S j) : ∃ Z : S (j+1), Refinement c Y.val Z.val (m j) := by
    have a := h.test j
    rw [← Y.property.2.2] at a
    obtain ⟨Z,r⟩ := a.refine Y.property.1 Y.property.2.1
    exact ⟨⟨Z,r.child,r.contains,by rw [r.periods,Y.property.2.2,h.next]⟩,r⟩
  choose f hf using e
  let seq : ∀ j, S j := Nat.rec (motive := S)
    ⟨Window.unit,Window.unit_good,h.start,h.base.symm⟩ f
  exact ⟨fun j ↦ (seq j).val,fun j ↦ (seq j).property.1,fun j ↦ (seq j).property.2.1,
    fun j ↦ (seq j).property.2.2,fun j ↦ hf j (seq j)⟩

namespace Realization

variable (h : Realization c q m W)
include h

public lemma increasing : StrictMono (fun j ↦ (W j).q) :=
  strictMono_nat_of_lt_succ fun j ↦ (h.refinement j).step

public lemma divides {j k : ℕ} (l : j ≤ k) : (W j).q ∣ (W k).q := by
  induction k,l using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k l ih => exact ih.trans (h.refinement k).dvd

public lemma before {j k : ℕ} (l : j ≤ k) {x : ℂ} (hx : x ∈ (W k).phase)
    {i : ℕ} (hi : i < (W k).q) (d : (W j).q ∣ i) :
    (quad c)^[i] x ∈ (W j).phase := by
  induction k,l using Nat.le_induction generalizing x i with
  | base =>
    rcases i.eq_zero_or_pos with rfl|p
    · exact hx
    · exact (hi.not_ge (Nat.le_of_dvd p d)).elim
  | succ k l ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := (h.refinement k).divide hi
    have da := (Nat.dvd_add_left (dvd_mul_of_dvd_left (h.divides l) b)).mp d
    rw [iterate_add_apply]
    exact ih ((h.refinement k).control b hb hx) ha da

public lemma stays (j : ℕ) : (0:ℂ) ∈ (W j).little c := by
  intro i
  obtain ⟨k,hk,lt⟩ := ((eventually_ge_atTop j).and
    (h.increasing.tendsto_atTop.eventually (eventually_gt_atTop ((W j).q*i)))).exists
  exact h.before hk (W k).zero_phase lt (dvd_mul_right _ _)

public theorem restriction (j : ℕ) (p : 1 < (W j).q) :
    ∃ V : Set ℂ, Primitive c (W j).q (W j).domain V ∧
      filled ((quad c)^[(W j).q]) (W j).domain = (W j).little c := by
  obtain ⟨s,a,e⟩ := h.param j
  have t := mem_closedBall_zero_iff.mp a
  have g := h.good j
  have u : (0:ℂ) ∈ (W j).little ((W j).param s) := e.symm ▸ h.stays j
  have f := g.filled_eq t
  have b := h.param j
  rw [← e] at b ⊢
  refine ⟨(W j).target s,?_,f⟩
  refine ⟨p,g.quadraticLike t,?_,?_,?_,?_⟩
  · rw [f]; exact u
  · rw [f]; exact g.little_compact t
  · rw [f]; exact g.little_connected t u
  · rw [f]; exact fun _ _ ↦ g.disjoint b

public theorem primitive : PrimitiveInfinite c := by
  have p (j : ℕ) : 1 < (W (j+1)).q :=
    lt_of_le_of_lt (W j).qp (h.increasing (Nat.lt_succ_self j))
  choose V k using fun j ↦ h.restriction (j+1) (p j)
  refine ⟨fun j ↦ (W (j+1)).q,fun j ↦ (W (j+1)).domain,V,
    (fun _ _ t ↦ h.increasing (Nat.succ_lt_succ t)),fun j ↦ h.divides (Nat.le_succ _),
    fun j ↦ (k j).1,fun j ↦ ?_⟩
  rw [(k (j+1)).2,(k j).2]
  exact (h.refinement _).little

public theorem periods : StrictMono (fun j ↦ Periods.period (h.good j).component) := by
  simp_rw [Window.Good.period_eq]
  exact h.increasing

public theorem ample : Ample c := by
  refine ample_of_scores (fun j ↦ (h.good j).component)
    (fun _ _ e ↦ h.periods.injective (congrArg Periods.period e)) (by norm_num : (0:ℝ) < 40) ?_
  intro j
  exact ((h.good j).score_bound (h.param j)).trans
    (le_mul_of_one_le_right (by norm_num) (by simp))

end Realization

namespace Successive

variable (h : Successive c q m)
include h

public theorem coverage : c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c := by
  obtain ⟨_,w⟩ := h.realize
  exact ⟨w.primitive.unbounded.infinite.exceptional_mem,w.primitive,w.ample⟩

public theorem uniform : ∃ U : ℕ → ↑components, Injective U ∧
    ∀ j, period (U j) = q j ∧ dist c (central (U j)).val ^ 2 * π ≤ 40*volume.real (U j).val := by
  obtain ⟨_,w⟩ := h.realize
  refine ⟨fun j ↦ (w.good j).component,fun _ _ e ↦ w.periods.injective (congrArg period e),
    fun j ↦ ⟨(w.good j).period_eq.trans (w.period j),?_⟩⟩
  rw [(w.good j).central_eq]
  exact (w.good j).area_bound (w.param j)

end Successive

public theorem null : volume {c : ℂ | ∃ q m, Successive c q m} = 0 := by
  refine measure_mono_null ?_ ample_null
  rintro c ⟨_,_,h⟩
  exact ⟨h.coverage.1.1,h.coverage.2.2⟩

end BlockData

end
end MandelbrotArea.Periods.Renorm
