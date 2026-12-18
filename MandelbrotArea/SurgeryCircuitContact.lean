module

public import MandelbrotArea.SurgeryCircuitHarnack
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
# An actual center estimate with only local competitors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

public lemma outside_erase (h : H ∈ I) :
    W₀.erase H \ I.erase H = W₀ \ I := by
  ext V
  by_cases y : V = H
  · subst V
    simp [h]
  simp [y]

public theorem local_identity (s : c ∉ attracting) (u : H ∈ near c n r) :
    (dist c (central H).val * jac H)^(n/period H) =
      influence c n H ((near c n r).erase H) *
        ‖outer c n (n%period H) r (central H)‖ := by
  have w := Distortion.whole_identity s (mem_near.mp u).1
  have v := Finset.erase_subset_erase H (near_sub c n r)
  have j := Nat.mod_le n (period H)
  have z := norm_pos_iff.mpr (dyn_before_return
    (n:=n%period H) (fun i _ ↦ Distortion.noncentral s i))
  rw [Distortion.allInfluence,← ratio_influence,ratio_split v,outside_erase u,norm_mul,
    ratio_influence c n H ((near c n r).erase H),tail_eq j c,norm_mul] at w
  apply mul_right_cancel₀ z.ne'
  rw [w,outer,norm_mul]
  ring

public theorem Gap.contact (g : Gap c n r) (s : c ∉ attracting) (u : H ∈ near c n r)
    (b : 1 ≤ B) (d : ∀ x ∈ Metric.sphere c (2*r), ‖dyn x n‖ ≤ B)
    (a : 1 ≤ C) (l : Low c C n) (k : 0 ≤ L)
    (e : dist c (central H).val * budget n B ≤ ((n/period H:ℕ):ℝ) * L * r)
    (p : 0 ≤ A) (z : influence c n H ((near c n r).erase H) ≤ A^(n/period H)) :
    dist c (central H).val * jac H ≤ A * C * Real.exp L := by
  obtain ⟨h,t⟩ := mem_near.mp u
  have w := g.compare s (Nat.mod_le n (period H)) b d a l t
    (by positivity : 0 ≤ ((n/period H:ℕ):ℝ) * L) e
  rw [Real.exp_nat_mul] at w
  have v := Nat.div_pos h (period_pos H)
  have y := pow_le_pow_right₀ a (show 1 ≤ n/period H from v)
  rw [pow_one] at y
  have q := one_pos.trans_le a
  apply le_of_pow_le_pow_left₀ v.ne' (by positivity)
  rw [local_identity s u,mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul z (w.trans (mul_le_mul_of_nonneg_right y (by positivity)))
    (norm_nonneg _) (by positivity)

public theorem Gap.nearest (g : Gap c n r) (s : c ∉ attracting) (h : Nearest c n H)
    (u : dist c (central H).val ≤ r)
    (b : 1 ≤ B) (d : ∀ x ∈ Metric.sphere c (2*r), ‖dyn x n‖ ≤ B)
    (a : 1 ≤ C) (l : Low c C n) (k : 0 ≤ L)
    (e : dist c (central H).val * budget n B ≤ ((n/period H:ℕ):ℝ) * L * r)
    (z : mass n (near c n r) ≤ m * (n/period H)) :
    dist c (central H).val * jac H ≤ 2^m * C * Real.exp L := by
  apply g.contact s (mem_near.mpr ⟨h.1,u⟩) b d a l k e (by positivity)
  have v : Outer c (dist c (central H).val) (near c n r) :=
    fun _ w ↦ h.2 _ (mem_near.mp w).1
  rw [← pow_mul]
  exact (influence_le v s n).trans (pow_le_pow_right₀ (by norm_num) z)

end Circuit

end
end MandelbrotArea.Periods.Surgery
