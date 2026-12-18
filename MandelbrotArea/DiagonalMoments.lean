module

public import MandelbrotArea.AreaDiagonal
public import MandelbrotArea.Factorial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Divisors

/-!
Every nonzero Fourier moment from finite algebraic data

Take the roots of a monic integer polynomial, deleting earlier
return times. The only infinite operation in each finite period
block is evaluation of a convergent rational diagonal at one.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Periods MeasureTheory Polynomial

open scoped Classical in
public def labels (q : ℕ) : Finset ℂ :=
  ((gleason (q-1)).aroots ℂ).toFinset.filter fun a ↦
    0 < q ∧ ∀ i < q-1, critical i a ≠ 0

public lemma in_labels {a : ℂ} {q : ℕ} :
    a ∈ labels q ↔ 0 < q ∧ critical (q-1) a = 0 ∧ ∀ i < q-1, critical i a ≠ 0 := by
  rw [labels,Finset.mem_filter,Multiset.mem_toFinset,mem_aroots,gleason_eval]
  exact ⟨fun ⟨⟨_,t⟩,p,u⟩ ↦ ⟨p,t,u⟩,fun ⟨p,t,u⟩ ↦ ⟨⟨(gleason_monic _).1.ne_zero,t⟩,p,u⟩⟩

public lemma center_injective : Injective (fun U ↦ (central U).val) :=
  fun U V e ↦ (central_spec U).symm.trans
    ((congrArg componentOf (show central U = central V from Subtype.ext e)).trans (central_spec V))

public lemma enumerate (q : ℕ) :
    labels q = (Collar.block q).image (fun U ↦ (central U).val) := by
  ext a
  rw [in_labels,Finset.mem_image]
  constructor
  · rintro ⟨p,t,u⟩
    let b : ↑centers := ⟨a,q-1,t⟩
    have j := index_spec b
    have y : index b = q-1 := le_antisymm
      (le_of_not_gt fun e ↦ j.2 _ e t) (le_of_not_gt fun e ↦ u _ e j.1)
    have k : period (componentOf b) = q := by
      rw [index] at y
      have := period_pos (componentOf b)
      omega
    exact ⟨componentOf b,Collar.mem_block.mpr k,congrArg Subtype.val
      (show central (componentOf b) = b from center_bijection.injective (central_spec _))⟩
  · rintro ⟨U,e,rfl⟩
    rw [← Collar.mem_block.mp e]
    refine ⟨period_pos _,?_⟩
    have t := index_spec (central U)
    rwa [index,central_spec] at t

@[expose] public def formula (q : ℕ) (a : ℂ) :=
  let C := Orbit.C a (q-1)
  let Φ := Orbit.Φ a (q-1)
  product (derivativeKernel C Φ) (reflect (valueKernel C Φ))

public lemma at_center {q : ℕ} {U : ↑components} (v : U ∈ Collar.block q) :
    formula q (central U).val = tensor (central U) := by
  unfold formula tensor derivativeAt valueAt
  rw [index,central_spec,Collar.mem_block.mp v]

public theorem label_spec {q : ℕ} {a : ℂ} (h : a ∈ labels q) :
    IsIntegral ℤ a ∧ (∃ F G, IsRat F ∧ IsRat G ∧ formula q a = product F G) ∧
      ∃ r : ℝ, 1 < r ∧ Summable (fun n : ℕ ↦ ‖six (formula q a) n‖ * r^n) := by
  refine ⟨center_integral (in_labels.mp h).2.1,?_⟩
  rw [enumerate] at h
  obtain ⟨U,u,rfl⟩ := Finset.mem_image.mp h
  rw [at_center u]
  exact ⟨rational_tensor _,converges _⟩

@[expose] public def block (q : ℕ) := ∑ a ∈ labels q, value (formula q a)

public theorem period (q : ℕ) : (area q:ℂ) = π*block q := by
  rw [Collar.area_block,Complex.ofReal_sum,block,enumerate,
    Finset.sum_image center_injective.injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U h
  rw [at_center h,← component,central_spec]

public theorem positive_moment {n : ℕ} (p : 0 < n) :
    moment n = -2*π*∑ q ∈ n.divisors, if 2*q ∣ n then block q else -block q := by
  rw [moment_finite p,Complex.ofReal_sum,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [signedArea,ite_eq_left (Nat.mem_divisors.mp hq).1]
  split <;> simp [period]

public theorem all_blocks :
    HasSum block ((volume.real attracting:ℂ)/π) := by
  have y : HasSum area (volume.real attracting) := by
    rw [attracting,← Grid.sum_area,period_sum.tsum_eq]
    exact period_sum
  refine ((Complex.hasSum_ofReal.mpr y).div_const (π:ℂ)).congr_fun fun q ↦ ?_
  rw [period,mul_div_cancel_left₀ _ (by exact_mod_cast Real.pi_pos.ne')]

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2*π*∑' q, block q := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e,all_blocks.tsum_eq,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast Real.pi_pos.ne')]

end
end MandelbrotArea.Diagonal
