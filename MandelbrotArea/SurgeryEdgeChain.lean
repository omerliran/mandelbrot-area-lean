module

public import MandelbrotArea.SurgeryEdgeLocation
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Arbitrarily many distinct nearby centers with geometric period bounds
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Edge

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


public theorem chain (H : ↑components) :
    ∃ F : ℕ → ↑components, F 0 = H ∧ Injective F ∧
      ∀ j : ℕ, 4*radius (F (j+1)) ≤ radius (F j) ∧
        period (F j) ≤ (4*10^14)^j * period H ∧
        dist (central H).val (central (F j)).val + 2*radius (F j) ≤ 2*radius H := by
  choose G y a b w using (fun U : ↑components ↦ next_center U
    (by norm_num : 0 < (1/4:ℝ)) (by norm_num))
  let F (j : ℕ) := G^[j] H
  have e (j : ℕ) : F (j+1) = G (F j) := iterate_succ_apply' G j H
  have r (j : ℕ) : 4*radius (F (j+1)) ≤ radius (F j) := by
    rw [e]
    linarith only [a (F j)]
  have z : StrictAnti (fun j ↦ radius (F j)) :=
    strictAnti_nat_of_succ_lt fun j ↦ by
      linarith only [r j,pos (F j)]
  have l (V : ↑components) : period (G V) ≤ 4*10^14 * period V := by
    have k : (period (G V):ℝ) ≤ 4*10^14 * period V := by linarith only [w V]
    exact_mod_cast k
  refine ⟨F,rfl,fun _ _ h ↦ z.injective (congrArg radius h),?_⟩
  intro j
  refine ⟨r j,?_⟩
  induction j with
  | zero => simp [F]
  | succ j ih =>
    rw [e]
    refine ⟨(l _).trans ?_,?_⟩
    · rw [pow_succ' _ j,mul_assoc (4*10^14) ((4*10^14)^j)]
      exact Nat.mul_le_mul_left _ ih.1
    linarith only [ih.2,b (F j),a (F j),pos (F j),
      dist_triangle (central H).val (central (F j)).val (central (G (F j))).val]

end Edge

end
end MandelbrotArea.Periods.Surgery
