module

public import MandelbrotArea.TipSigns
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
# A dynamical barrier for complex levels near minus two

A bounded point without a side must be fixed. This excludes an
unclassified image of a small point in a level, by the fiber lemma.
A sign change across a circle then traps the whole little filled set.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Tip
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P K U V : Set ℂ}

open Expansion

@[expose] public def undecided (c x : ℂ) := ∀ b, x ∉ side c b

public lemma undecided.inside (h : undecided c x) : middle x := by
  have a : ¬ (1/16 < x.re+1) := fun s ↦ h true (outside s)
  have b : ¬ (x.re+1 < -1/16) := fun s ↦ h false (outside s)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

public lemma undecided.advance (h : undecided c x) (n : ℕ) :
    undecided c (point c x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [point_step]
    intro b a
    obtain ⟨j,v⟩ := mem_iUnion.mp a
    apply ih (!b)
    refine mem_iUnion.mpr ⟨j+1,ih.inside,?_⟩
    simpa using v

public lemma apart (c : ℂ) (a : middle x) (b : middle y) :
    (3/2)*‖x-y‖ ≤ ‖quad c x - quad c y‖ := by
  have t := Complex.abs_re_le_norm (x+y)
  have u := abs_lt.mp a
  have v := abs_lt.mp b
  rw [Complex.add_re] at t
  rw [quad,quad,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (x.re+y.re)]) (norm_nonneg _)

public theorem undecided.fixed (h : undecided c x) (a : bounded c x) : quad c x = x := by
  have e (n) : (3/2:ℝ)^n * ‖quad c x-x‖ ≤ ‖point c x (n+1) - point c x n‖ := by
    induction n with
    | zero => simp [point]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 3/2)).trans
        (by simpa only [← point_step] using
          apart c (h.advance (n+1)).inside (h.advance n).inside)
  by_contra t
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr t)
  obtain ⟨n,v⟩ := pow_unbounded_of_one_lt (4/‖quad c x-x‖) (by norm_num : (1:ℝ) < 3/2)
  have d := ((div_lt_iff₀ p).mp v).trans_le ((e n).trans (norm_sub_le _ _))
  linarith [a (n+1),a n]

public lemma classified (h : Level c q U V) (a : x ∈ filled ((quad c)^[q]) U)
    (v : ‖x‖ ≤ 1/2) (l : i ≤ q) : ∃ b, point c x i ∈ side c b := by
  by_contra! e
  have u : undecided c (point c x i) := e
  have d := landing h a l rfl (u.fixed ((level_bound h a).advance i))
  have w := abs_lt.mp u.inside
  linarith [neg_le_abs (point c x i).re,Complex.abs_re_le_norm (point c x i)]

public theorem barrier (h : Level c q U V) (k : Narrow c) (l : i ≤ q)
    (p : 0 < r) (a : r ≤ 1/2) (b : point c 0 i ∈ side c true)
    (m : ∀ x, bounded c x → ‖x‖ = r → point c x i ∈ side c false) :
    ∀ z ∈ filled ((quad c)^[q]) U, ‖z‖ < r := by
  let A := {x : ℂ | ‖x‖ < r ∧ point c x i ∈ side c true}
  let D := {x : ℂ | r < ‖x‖ ∨ point c x i ∈ side c false}
  have v : Continuous (fun x ↦ point c x i) := (point_continuous i).comp
    (continuous_const.prodMk continuous_id)
  have ao : IsOpen A := (isOpen_lt continuous_norm continuous_const).inter
    ((open_side _ _).preimage v)
  have so : IsOpen D := (isOpen_lt continuous_const continuous_norm).union
    ((open_side _ _).preimage v)
  have cover : filled ((quad c)^[q]) U ⊆ A ∪ D := by
    intro x hx
    rcases lt_trichotomy ‖x‖ r with w|w|w
    · obtain ⟨b,hb⟩ := classified h hx (w.le.trans a) l
      cases b
      · exact Or.inr (Or.inr hb)
      · exact Or.inl ⟨w,hb⟩
    · exact Or.inr (Or.inr (m x (level_bound h hx) w))
    · exact Or.inr (Or.inl w)
  intro z hz
  rcases cover hz with f|f
  · exact f.1
  obtain ⟨x,hx,⟨t,w⟩,y⟩ := h.connected.2 A D ao so cover
    ⟨0,h.critical,by rwa [norm_zero],b⟩ ⟨z,hz,f⟩
  exact (k.separate ((level_bound h hx).advance i) w (y.resolve_left t.not_gt)).elim

end
end MandelbrotArea.Periods.Renorm.Tip
