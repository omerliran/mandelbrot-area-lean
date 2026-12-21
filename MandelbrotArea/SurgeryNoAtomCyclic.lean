module

public import MandelbrotArea.SurgeryRootFloorOrbitMoving
public import MandelbrotArea.SurgeryRootFloorShiftLocus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A finite-dimensional annihilator for an arbitrary summable sequence
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


private lemma bounded_family {d : ℕ} [NeZero d] (h : Summable b)
    (v : ZMod d → ℂ) (k : ZMod d) :
    Summable fun j : ℤ ↦ b j * v (j+k) := by
  obtain ⟨l,_,a⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖)
    Finset.univ_nonempty
  refine .of_norm_bounded (h.norm.mul_right ‖v l‖) fun j ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (a _ (Finset.mem_univ _)) (norm_nonneg _)

/-- A cyclic convolution has a vector of norm one that vanishes
after convolution off a single residue, even if the matrix is singular. -/
public theorem cyclic {d : ℕ} [NeZero d] (h : Summable b) :
    ∃ (v : ZMod d → ℂ) (l : ZMod d), v l = 1 ∧ (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ k : ZMod d, k ≠ 0 → ∑' i : ℤ, b i * v (i+k) = 0 := by
  let L : (ZMod d → ℂ) →ₗ[ℂ] ({k : ZMod d // k ≠ 0} → ℂ) :=
    { toFun := fun v k ↦ ∑' i : ℤ, b i * v (i+k.val)
      map_add' := by
        intro v w
        ext k : 1
        simp only [Pi.add_apply,mul_add,(bounded_family h v k.val).tsum_add
          (bounded_family h w k.val)]
      map_smul' := by
        intro r v
        ext k : 1
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        rw [← tsum_mul_left]
        exact tsum_congr fun i ↦ mul_left_comm _ _ _ }
  have ne : L.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi,Module.finrank_pi]
    exact Fintype.card_subtype_lt (x:=(0 : ZMod d)) (not_not.mpr rfl)
  obtain ⟨v,w,t⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨l,_,a⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖)
    Finset.univ_nonempty
  have p : v l ≠ 0 := by
    intro o
    apply t
    ext i : 1
    exact norm_le_zero_iff.mp (by simpa [o] using a i (Finset.mem_univ i))
  refine ⟨fun i ↦ v i / v l,l,div_self p,fun i ↦ ?_,fun k e ↦ ?_⟩
  · rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr p),one_mul]
    exact a i (Finset.mem_univ i)
  simp only [← mul_div_assoc,tsum_div_const]
  have eq : (∑' i : ℤ, b i * v (i+k)) = 0 :=
    congrFun (LinearMap.mem_ker.mp w) ⟨k,e⟩
  rw [eq,zero_div]
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
