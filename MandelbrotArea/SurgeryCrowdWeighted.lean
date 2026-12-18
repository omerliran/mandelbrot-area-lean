module

public import MandelbrotArea.SurgeryCrowdContact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Choosing the center by distance divided by squared multiplicity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Crowd

open Visits Cluster Circuit
open scoped Classical
variable {H G : ↑components} {I J : Finset (↑components)} {d t₀ : ℝ}

public structure Selected (c : ℂ) (n : ℕ) (H : ↑components) : Prop where
  period_le : period H ≤ n
  best : ∀ G : ↑components, period G ≤ n →
    (times n G)^2 * dist c (central H).val ≤
      (times n H)^2 * dist c (central G).val

public lemma selected_eventually (c : ℂ) :
    ∀ᶠ n in atTop, ∃ H : ↑components, Selected c n H := by
  filter_upwards [nearest_eventually c] with n s
  obtain ⟨V,v⟩ := s
  obtain ⟨H,m,k⟩ := (cutoff n).exists_min_image
    (fun G ↦ dist c (central G).val / (times n G)^2) ⟨V,mem_cutoff.mpr v.1⟩
  have p := mem_cutoff.mp m
  refine ⟨H,p,fun G h ↦ ?_⟩
  have b := one_pos.trans_le (times_one p)
  have r := one_pos.trans_le (times_one h)
  have a := (div_le_div_iff₀ (pow_pos b 2) (pow_pos r 2)).mp (k G (mem_cutoff.mpr h))
  exact (mul_comm _ _).trans_le (a.trans_eq (mul_comm _ _))

public lemma log_sq (p : 0 ≤ t) (b : 0 ≤ r) (h : t ≤ r^2) :
    Real.log (1+t) ≤ 2*r := by
  have k := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) 2
  rw [← Real.exp_nat_mul] at k
  norm_num at k
  rw [Real.log_le_iff_le_exp (by positivity)]
  linarith only [k,h,b]

public lemma Selected.charge (y : Selected c n H) (s : c ∉ attracting)
    (h : period G ≤ n) :
    Crowd.charge c n (dist c (central H).val) G ≤ 2*times n H := by
  have p := center_dist_pos s G
  have q := one_pos.trans_le (times_one h)
  have t := times_nonneg n H
  have w : dist c (central H).val / dist c (central G).val ≤ (times n H/times n G)^2 := by
    rw [div_pow,div_le_div_iff₀ p (pow_pos q 2),mul_comm _ ((times n G)^2)]
    exact y.best G h
  apply (mul_le_mul_of_nonneg_left (log_sq (by positivity) (by positivity) w) q.le).trans
  field_simp
  exact le_rfl

public lemma Selected.total (y : Selected c n H) (s : c ∉ attracting)
    (I : Finset (↑components)) (h : I ⊆ cutoff n) :
    Crowd.total c n (dist c (central H).val) I ≤ 2*I.card * times n H := by
  have k := Finset.sum_le_sum (s:=I) (fun G m ↦ y.charge s (mem_cutoff.mp (h m)))
  rw [Finset.sum_const,nsmul_eq_mul] at k
  exact k.trans_eq (by ring)

end Crowd

end
end MandelbrotArea.Periods.Surgery
