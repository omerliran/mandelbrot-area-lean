module

public import MandelbrotArea.SurgeryActivation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A strict fractional exponent for paid areas
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

variable {Q : Cuts} {d : Step} {α : ℝ}

public lemma Entry.width_nonneg (e : Entry c R τ L n S i d) (p : 0 < R) :
    0 ≤ d.width R :=
  div_nonneg (div_nonneg (mul_nonneg e.margin_pos.le (norm_nonneg _)) (by norm_num)) p.le

@[expose] public def exponent (α : ℝ) := 2*α/(2+α)

public lemma exponent_bounds (p : 1 < α) (u : α < 2) :
    2/3 < exponent α ∧ exponent α < 1 := by
  have h : 0 < 2+α := by linarith
  rw [exponent,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> linarith

public lemma fractional_product (p : 1 < α) (e : 0 ≤ b) (v : 0 ≤ t) :
    (b*t)^exponent α ≤ b^α+t^2 := by
  have d : 0 < 2+α := by linarith
  let u := 2/(2+α)
  let v₀ := α/(2+α)
  have a : 0 ≤ u := div_nonneg (by norm_num) d.le
  have y : 0 ≤ v₀ := div_nonneg (by linarith) d.le
  have s : u+v₀=1 := by unfold u v₀; rw [← add_div,div_self d.ne']
  have z := Real.rpow_nonneg e α
  have x := sq_nonneg t
  have h := Real.geom_mean_le_arith_mean2_weighted a y z x s
  rw [← Real.rpow_mul e,← Real.rpow_two t,← Real.rpow_mul v,
    show α*u = exponent α by unfold exponent u; ring,
    show 2*v₀ = exponent α by unfold exponent v₀; ring,
    Real.rpow_two,← Real.mul_rpow e v] at h
  exact h.trans (add_le_add (mul_le_of_le_one_left z (by linarith only [y,s]))
    (mul_le_of_le_one_left x (by linarith only [a,s])))

public lemma Entry.fractional (e : Entry c R τ L n S i d) (p : 0 < R) (a : 1 < α) :
    (price c R τ i * d.margin^2)^exponent α ≤
      (1024:ℝ)^exponent α * ((d.mass R τ)^α + (d.width R)^2) := by
  have m : 0 ≤ d.mass R τ := e.paid.nonneg
  have w := e.width_nonneg p
  rw [e.product p,mul_assoc,Real.mul_rpow (by norm_num) (mul_nonneg m w)]
  exact mul_le_mul_of_nonneg_left (fractional_product a m w) (by positivity)

@[expose] public def Cuts.fraction (Q : Cuts) (c : ℂ) (R τ σ : ℝ) :=
  Q.sum (fun j d ↦ (price c R τ j * d.margin^2)^σ)

public structure Fractional (σ M : ℝ) : Prop where
  lower : 2/3 < σ
  upper : σ < 1
  pos : 0 < M
  cost : ∀ {c R τ L n S i f Q}, History c R τ L n S i f Q → 0 < R →
    Q.fraction c R τ σ ≤ M

/-- The exponent is uniform in all dynamical data. -/
public theorem fractional : ∃ σ M, Fractional σ M := by
  obtain ⟨α,D,p,q,d,h⟩ := Univalent.Packing.packing
  obtain ⟨x,y⟩ := exponent_bounds p q
  refine ⟨exponent α,(1024:ℝ)^exponent α*(D+1048576),x,y,by positivity,?_⟩
  intro c R τ L n S i f Q b r
  have a : Q.sum (fun _ v ↦ (v.mass R τ)^α) ≤ D :=
    h (ordered (G:=fun j ↦ (Q.data j).source) (V₀:=fun j ↦ (Q.data j).mark)
      (I:=Q.indices) fun j m ↦ (b.entries j m).paid)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add a b.widths)
    (by positivity : 0 ≤ (1024:ℝ)^exponent α))
  unfold Cuts.fraction Cuts.sum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j m ↦ (b.entries j m).fractional r p

end
end MandelbrotArea.Periods.Surgery
