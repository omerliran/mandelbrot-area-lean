module

public import MandelbrotArea.RadialSumFlux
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

/-!
# Parabolic velocities as area quadrature
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Polynomial

public lemma roots (h : 0 < q) (f : ℂ → ℂ) :
    average q f = (∑ w ∈ nthRootsFinset q (1:ℂ), f w) / q := by
  unfold average
  congr 1
  refine Finset.sum_bij (fun k _ ↦ rotor q ^ k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k _
    rw [mem_nthRootsFinset h,pow_right_comm,(primitive h).pow_eq_one,one_pow]
  · exact fun _ a _ b e ↦ (primitive h).pow_inj (Finset.mem_range.mp a) (Finset.mem_range.mp b) e
  · have : NeZero q := ⟨h.ne'⟩
    intro w e
    obtain ⟨k,r,v⟩ := (primitive h).eq_pow_of_pow_eq_one ((mem_nthRootsFinset h _).mp e)
    exact ⟨k,Finset.mem_range.mpr r,v⟩

@[expose] public def nontrivial (q : ℕ) := (nthRootsFinset q (1:ℂ)).erase 1

public lemma divisors (h : 0 < q) (e : w ∈ nontrivial q) :
    1 < orderOf w ∧ orderOf w ∣ q := by
  obtain ⟨a,b⟩ := Finset.mem_erase.mp e
  have y := orderOf_dvd_of_pow_eq_one ((mem_nthRootsFinset h _).mp b)
  have p := Nat.pos_of_dvd_of_pos y h
  exact ⟨lt_of_le_of_ne p (Ne.symm (mt orderOf_eq_one_iff.mp a)),y⟩

@[expose] public def satellite (U : ↑components) (w : ℂ) : ↑components :=
  if h : 1 < orderOf w then (child U (IsPrimitiveRoot.orderOf w) h).choose else U

public lemma attaches (U : ↑components) (p : 1 < orderOf w) :
    Child U (satellite U w) w (orderOf w) := by
  rw [satellite,dite_eq_left p]
  exact (child U (IsPrimitiveRoot.orderOf w) p).choose_spec

@[expose] public def rootFlux (U : ↑components) :=
  (π:ℂ) * deriv (extended U) 1 * conj (extended U 1)

public lemma discharge (U : ↑components) (p : 1 < orderOf w) :
    flux (extended U) w = -(orderOf w : ℂ)^2 * rootFlux (satellite U w) := by
  obtain ⟨R,h⟩ := (attaches U p).contact
  rw [flux,h.root,rootFlux]
  linear_combination ((π:ℂ) * conj (extended (satellite U w) 1)) * h.scale

@[expose] public def sample (U : ↑components) (q : ℕ) :=
  (rootFlux U - ∑ w ∈ nontrivial q, (orderOf w : ℂ)^2 * rootFlux (satellite U w)) / (q:ℂ)

public theorem exact_sample (U : ↑components) (h : 0 < q) :
    sample U q = average q (flux (extended U)) := by
  rw [sample,roots h]
  have p : (1:ℂ) ∈ nthRootsFinset q 1 := (mem_nthRootsFinset h _).mpr (one_pow _)
  rw [← Finset.add_sum_erase _ _ p,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 2
  · simp [rootFlux,flux]
  · refine Finset.sum_congr rfl fun w e ↦ ?_
    rw [discharge U (divisors h e).1,neg_mul]

public theorem geometric_sample (e : Collar U r) (h : 1 ≤ s) (l : s < 1 + r) (p : 0 < q) :
    ‖sample U q - (volume.real U.val:ℂ)‖ * s^q ≤ budget (extended U) s := by
  rw [exact_sample U p]
  exact geometric e h l p

public theorem sample_limit (U : ↑components) :
    Tendsto (sample U) atTop (𝓝 (volume.real U.val:ℂ)) :=
  (boundary_limit U).congr' ((eventually_gt_atTop 0).mono fun _ h ↦ (exact_sample U h).symm)

public theorem prime_sample (U : ↑components) (h : q.Prime) :
    sample U q = rootFlux U / (q:ℂ) - q * ∑ w ∈ nontrivial q, rootFlux (satellite U w) := by
  have y (w) (e : w ∈ nontrivial q) : orderOf w = q := by
    obtain ⟨p,d⟩ := divisors h.pos e
    exact ((h.dvd_iff_eq p.ne').mp d).symm
  have t := Finset.sum_congr (s₁:=nontrivial q) (s₂:=nontrivial q) rfl
    (f:=fun w ↦ (orderOf w : ℂ)^2 * rootFlux (satellite U w))
    (g:=fun w ↦ (q:ℂ)^2 * rootFlux (satellite U w))
    (fun w e ↦ by rw [y w e])
  have d : (q:ℂ) ≠ 0 := by exact_mod_cast h.ne_zero
  rw [sample,t,← Finset.mul_sum,sub_div]
  field_simp

public theorem prime_limit (U : ↑components) {Q : ℕ → ℕ}
    (p : ∀ n, (Q n).Prime) (u : Tendsto Q atTop atTop) :
    Tendsto (fun n ↦ -(Q n : ℂ) * ∑ w ∈ nontrivial (Q n), rootFlux (satellite U w))
      atTop (𝓝 (volume.real U.val:ℂ)) := by
  have h : Tendsto (fun n ↦ rootFlux U / (Q n : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).comp u).const_mul (rootFlux U)
  have l := ((sample_limit U).comp u).sub h
  rw [sub_zero] at l
  apply l.congr'
  refine Eventually.of_forall fun n ↦ ?_
  simp only [comp_apply,prime_sample U (p n)]
  ring

end
end MandelbrotArea.Periods.RadialSum
