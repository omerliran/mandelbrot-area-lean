module

public import MandelbrotArea.RadialSumQuadraticZeta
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

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Filtering all derivative weights by exact order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

open Polynomial
variable {F : ℂ → ℝ} {A : ℝ}

@[expose] public def discount (p : ℕ) (w : Turn) := 1/(orderOf w.val:ℝ)^p

@[expose] public def pcharge (p : ℕ) (F : ℂ → ℝ) (q : ℕ) (w : ℂ) : ℝ :=
  (if w ∈ nontrivial q then F w else 0) / (q:ℝ)^p

public lemma power_rows (F : ℂ → ℝ) (q p : ℕ) :
    HasSum (pcharge p F q) ((∑ w ∈ nontrivial q, F w)/(q:ℝ)^p) := by
  have e : (∑ w ∈ nontrivial q, pcharge p F q w) = (∑ w ∈ nontrivial q, F w)/(q:ℝ)^p := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun w h ↦ by simp [pcharge,h])
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero (fun w h ↦ by simp [pcharge,h])

public lemma power_columns (F : ℂ → ℝ) (e₀ : 1 < p) (w : Turn) :
    HasSum (fun q ↦ pcharge p F q w.val) ((zeta p) * (discount p w * F w)) := by
  let d := orderOf w.val
  have dp : 0 < d := zero_lt_one.trans w.property
  have a : Injective (fun n : ℕ ↦ d*n) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left dp e
  have b (n : ℕ) (h : n ∉ range (fun n : ℕ ↦ d*n)) : pcharge p F n w.val = 0 := by
    rcases n.eq_zero_or_pos with rfl|e
    · simp [pcharge,zero_pow (show p ≠ 0 by omega)]
    have v : w.val ∉ nontrivial n := fun y ↦
      let ⟨k,z⟩ := (power e).mp y |>.2
      h ⟨k,z.symm⟩
    simp [pcharge,v]
  apply (a.hasSum_iff b).mp
  refine ((zeta_sum e₀).mul_right (discount p w * F w)).congr_fun ?_
  intro n
  rcases n.eq_zero_or_pos with rfl|e
  · simp [pcharge,zero_pow (show p ≠ 0 by omega)]
  have t : w.val ∈ nontrivial (d*n) := (power (Nat.mul_pos dp e)).mpr ⟨w.property,dvd_mul_right _ _⟩
  simp only [Function.comp_apply,pcharge,t,ite_true,discount,d,Nat.cast_mul,mul_pow]
  ring

public lemma filter_rows (F : ℂ → ℝ) (q p : ℕ) (e₀ : 1 < p) :
    HasSum (fun w : Turn ↦ pcharge p F q w) ((∑ w ∈ nontrivial q, F w)/(q:ℝ)^p) := by
  apply (Subtype.val_injective.hasSum_iff (f:=pcharge p F q) ?_).mpr (power_rows F q p)
  intro w e
  rcases q.eq_zero_or_pos with rfl|h
  · simp [pcharge,zero_pow (show p ≠ 0 by omega)]
  have b : w ∉ nontrivial q := fun u ↦ e ⟨⟨w,(divisors h u).1⟩,rfl⟩
  simp [pcharge,b]

/-- Grouping the same angle at every multiple of its exact order introduces
the single factor ζ(p). -/
public theorem power_filter (e₀ : 1 < p) (u : ∀ w, 0 ≤ F w)
    (h : HasSum (fun q : ℕ ↦ (∑ w ∈ nontrivial q, F w)/(q:ℝ)^p) A) :
    HasSum (fun w : Turn ↦ discount p w * F w.val) (A/(zeta p)) := by
  let G := fun t : ℕ × Turn ↦ pcharge p F t.1 t.2
  have e (q : ℕ) : ∑' w : Turn, G (q,w) = (∑ w ∈ nontrivial q, F w)/(q:ℝ)^p :=
    (filter_rows F q p e₀).tsum_eq
  have b : 0 ≤ G := fun p ↦ div_nonneg (by split; exact u _; exact le_rfl) (by positivity)
  have s : Summable G := by
    apply (summable_prod_of_nonneg b).mpr
    refine ⟨fun q ↦ (filter_rows F q p e₀).summable,?_⟩
    simp_rw [e]
    exact h.summable
  have r : HasSum (fun p : Turn × ℕ ↦ G p.swap) A := by
    have l := s.prod_symm.hasSum
    have a : (∑' p : Turn × ℕ, G p.swap) = ∑' p, G p := (Equiv.prodComm _ _).tsum_eq G
    rw [a] at l
    rw [s.tsum_prod] at l
    simp_rw [e] at l
    rw [h.tsum_eq] at l
    exact l
  have l := r.prod_fiberwise (g:=fun w ↦ (zeta p) * (discount p w * F w.val)) (power_columns F e₀)
  exact (l.div_const (zeta p)).congr_fun fun w ↦ (mul_div_cancel_left₀ _ (zeta_pos e₀).ne').symm

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
