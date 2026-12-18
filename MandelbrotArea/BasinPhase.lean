module

public import MandelbrotArea.UniformJet
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.Divisors
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The phase selected by the critical point

For an attracting cycle there is a unique marking approached by the
critical point at multiples of the period. The earlier critical values
are excluded from this particular basin when the period is exact.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

@[expose] public def Approaches (c p : ℂ) (q : ℕ) (z : ℂ) :=
  Tendsto (fun i : ℕ ↦ ((quad c)^[q])^[i] z) atTop (𝓝 p)

public lemma Approaches.forth (a : Approaches c p q z) (j : ℕ) :
    Approaches c (point c p j) q (point c z j) := by
  have t := (iterate_entire c j p (mem_univ _)).continuousAt.tendsto.comp a
  apply t.congr'
  exact Eventually.of_forall fun i ↦ by
    rw [comp_apply,← iterate_mul,← iterate_add_apply,Nat.add_comm,iterate_add_apply,
      iterate_mul,point]

public lemma Approaches.back (i : ℕ) :
    Approaches c p q (((quad c)^[q])^[i] z) ↔ Approaches c p q z := by
  unfold Approaches
  simp only [← iterate_add_apply]
  exact tendsto_add_atTop_iff_nat (f := fun j ↦ ((quad c)^[q])^[j] z) i

public lemma attracting_neighborhood (h : Attracts c p q) :
    ∃ R : ℝ, 0 < R ∧ MapsTo ((quad c)^[q]) (ball p R) (ball p R) ∧
      ∀ z ∈ ball p R, Approaches c p q z := by
  obtain ⟨R,b,r,v,l,k,u⟩ := trap h
  have m (x : ℂ) (hx : x ∈ closedBall p R) :
      dist ((quad c)^[q] x) p ≤ b * dist x p := by
    have y := (convex_closedBall p R).norm_image_sub_le_of_norm_deriv_le
      (f := (quad c)^[q]) (fun y _ ↦ (iterate_entire c q y (mem_univ _)).differentiableAt)
      u (mem_closedBall_self r.le) hx
    rwa [h.fix,← dist_eq_norm,← dist_eq_norm] at y
  refine ⟨R,r,fun x hx ↦ (m x (ball_subset_closedBall hx)).trans_lt
    ((mul_le_of_le_one_left dist_nonneg l.le).trans_lt hx),fun x hx ↦ ?_⟩
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one v.le l).mul_const (dist x p)
  rw [zero_mul] at t
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ ↦ dist_nonneg) ?_
  intro i
  change dist (((quad c)^[q])^[i] x) p ≤ b^i * dist x p
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    exact (m _ (k.iterate i (ball_subset_closedBall hx))).trans (mul_le_mul_of_nonneg_left ih v.le)

public lemma critical_phase (h : Attracts c p q) :
    ∃ y, Attracts c y q ∧ Approaches c y q 0 ∧ mulAt c y q = mulAt c p q := by
  obtain ⟨R,r,_,b⟩ := attracting_neighborhood h
  obtain ⟨μ,d,u⟩ := h.derivative
  obtain ⟨i,hi⟩ := critical_approach h.fix d u r
  let j := q*(i+1)-(i+1)
  have e : j+(i+1) = q*(i+1) := Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h.pos)
  have v := NeutralCycle.weight_turn (p := p) (c := c) h.pos h.fix j
  have a : Approaches c p q ((quad c)^[i+1] 0) := by
    rw [zero_start,critical_eq]
    exact b _ hi
  have s := a.forth j
  unfold point at s
  rw [← iterate_add_apply,e,iterate_mul,Approaches.back] at s
  refine ⟨point c p j,⟨h.pos,(show IsPeriodicPt (quad c) q p from h.fix).apply_iterate j,
    mulAt c p q,?_,?_⟩,s,v⟩
  · rw [← v]
    exact (state _ _ _).2
  · rw [d.unique (state _ _ _).2] at u
    exact u

public structure Phase (c p : ℂ) (n : ℕ) : Prop where
  exact_period : c ∈ layer (n+1)
  cycle : Attracts c p (n+1)
  selected : Approaches c p (n+1) 0

public lemma Phase.excludes (h : Phase c p n) (i : ℕ) (l : i < n) :
    ¬ Approaches c p (n+1) (critical i c) := by
  intro a
  rw [← zero_start] at a
  have w : IsPeriodicPt (quad c) (i+1) p := tendsto_nhds_unique
    (h.selected.forth (i+1)) a
  have t := w.minimalPeriod_dvd
  rw [layer_minimal h.exact_period h.cycle] at t
  exact (Nat.not_succ_le_self i) (by have := Nat.le_of_dvd (Nat.succ_pos _) t; omega)

end
end MandelbrotArea.Periods.ReturnJet
