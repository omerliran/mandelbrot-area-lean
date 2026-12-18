module

public import MandelbrotArea.SurgeryApproachRadial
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
# Combining radial access and the remaining length in physical coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

public lemma omission (s : c ∉ attracting) (G : ↑components) :
    c ∉ Dirichlet.g G '' ball 0 1 := by
  rw [Dirichlet.image]
  exact fun h ↦ s (by rw [← components_cover]; exact mem_iUnion.mpr ⟨_,h⟩)

public lemma univalent (G : ↑components) : Univalent.Sheet (Dirichlet.g G) :=
  ⟨(inverseBranch (central G)).analytic,(inverseBranch (central G)).injective⟩

public lemma radial_transfer (s : c ∉ attracting) (G : ↑components)
    (h : t ∈ Icc (0:ℝ) 1) (v : ‖z‖ < 1) :
    (1-‖z‖)^2 * dist (Dirichlet.g G (z*t)) c ≤
      4 * (1-‖z*(t:ℂ)‖)^2 * dist (Dirichlet.g G z) c := by
  have l := radial_disk h v
  have a : c ∉ (Dirichlet.g G ∘ mobius (z*t)) '' ball 0 1 := by
    rintro ⟨y,b,w⟩
    exact omission s G ⟨_,mapsTo_mobius l b,w⟩
  have j := ((univalent G).shifted l).opposite a (norm_mobius_lt_one l v)
  rw [comp_apply,comp_apply,mobius_zero,mobius_mobius l v] at j
  apply (mul_le_mul_of_nonneg_left j (sq_nonneg _)).trans
  rw [← mul_assoc,mul_comm ((1-‖z‖)^2)]
  exact mul_le_mul_of_nonneg_right (stretch_factor h v) dist_nonneg

public lemma split (G : ↑components) (v : ‖z‖ < 1) (b : η ≤ 1)
    (k : dist (Dirichlet.g G z) c ≤ η * dist c (central G).val) :
    ∃ t ∈ Icc (0:ℝ) 1, dist (Dirichlet.g G (z*t)) c = η * dist c (central G).val := by
  have y : ContinuousOn (fun t : ℝ ↦ Dirichlet.g G (z*t)) (Icc 0 1) :=
    (univalent G).ana.continuousOn.comp (continuous_const.mul
      Complex.continuous_ofReal).continuousOn (fun _ h ↦ mem_ball_zero_iff.mpr (radial_disk h v))
  have h : ContinuousOn (fun t : ℝ ↦ dist (Dirichlet.g G (z*t)) c) (Icc 0 1) := by
    simp only [dist_eq_norm]
    exact (y.sub continuousOn_const).norm
  apply intermediate_value_Icc' zero_le_one h
  constructor
  · simpa only [Complex.ofReal_one,mul_one] using k
  rw [Complex.ofReal_zero,mul_zero,show Dirichlet.g G 0 = (central G).val
    from (inverseBranch _).center,dist_comm]
  exact mul_le_of_le_one_left dist_nonneg b

public theorem transfer (s : c ∉ attracting) (G : ↑components) (v : ‖z‖ < 1)
    (b : η ≤ 1) (k : dist (Dirichlet.g G z) c ≤ η * dist c (central G).val) :
    ∃ y : ℂ, ‖y‖ < 1 ∧
      (1-η)*dist c (central G).val ≤ dist (Dirichlet.g G y) (central G).val ∧
      (1-‖z‖)^2 * (η * dist c (central G).val) ≤
        4*(1-‖y‖)^2 * dist (Dirichlet.g G z) c := by
  obtain ⟨t,h,m⟩ := split G v b k
  refine ⟨_,radial_disk h v,?_,by rw [← m]; exact radial_transfer s G h v⟩
  linarith only [m,dist_triangle_left c (central G).val (Dirichlet.g G (z*t))]

end Approach

end
end MandelbrotArea.Periods.Surgery
