module

public import MandelbrotArea.ShiftRoot
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The unit circle test for a polynomial in the shift
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.CenterMotion
noncomputable section


variable {a b z w : ℂ} {n i j k : ℕ} {r R : ℝ}

@[expose] public def shift : Module.End ℂ (ℕ → ℂ) where
  toFun v k := v (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public theorem decay {v : ℕ → ℂ} {D : ℝ} (p : ℂ[X]) (hp : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0)
    (bv : ∀ k, ‖v k‖ ≤ D) (h : Tendsto (aeval shift p v) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  have ne : p ≠ 0 := fun e ↦ hp 1 norm_one (by rw [e,eval_zero])
  by_cases d : p.natDegree = 0
  · obtain ⟨t,rfl⟩ := natDegree_eq_zero.mp d
    have nt : t ≠ 0 := by simpa using hp 1 norm_one
    rw [aeval_C,Module.algebraMap_end_apply] at h
    have g := h.const_mul t⁻¹
    rw [mul_zero] at g
    exact g.congr' (Eventually.of_forall fun k ↦ inv_mul_cancel_left₀ nt (v k))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p (by simpa [degree_eq_natDegree ne] using d)
  have nt : ‖t‖ ≠ 1 := fun e ↦ hp t e ht
  obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr ht
  rw [mul_comm] at e
  have nq : q ≠ 0 := fun eq ↦ ne (by rw [e,eq,zero_mul])
  have small : q.natDegree < p.natDegree := by
    rw [e,natDegree_mul nq (X_sub_C_ne_zero _),natDegree_X_sub_C]
    omega
  have hq : ∀ z : ℂ, ‖z‖ = 1 → q.eval z ≠ 0 := by
    intro z hz ez
    apply hp z hz
    rw [e,eval_mul,ez,zero_mul]
  rw [e,map_mul,Module.End.mul_apply,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,
    Module.algebraMap_end_apply] at h
  apply kill_root bv nt
  refine decay q hq (D := D + ‖t‖ * D) (fun k ↦ ?_) h
  refine (norm_sub_le _ _).trans (add_le_add (bv (k+1)) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (bv k) (norm_nonneg t)
termination_by p.natDegree

end
end MandelbrotArea.Periods.Renorm.CenterMotion
