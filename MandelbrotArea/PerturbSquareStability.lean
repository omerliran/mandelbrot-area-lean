module

public import MandelbrotArea.PerturbSquareScale
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
/-!
# Stability of a marked branched cover, in coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Folding
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Surgery.Perturb
open DiskIndex
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}

/-- Stability of a marked branched cover. Both disks may move. The
source disk is exactly the full preimage in the buffer, and is confined
to a uniformly smaller disk. -/
public theorem stable (p : 0 < r) (q : r < R) (l : R < B) :
    ∃ δ > 0, ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 B) → deriv g 0 = 0 →
      (∀ z ∈ ball 0 B, ‖g z - z^2‖ ≤ δ) →
      let D := ball 0 R ∩ g ⁻¹' ball (g 0) (r^2)
      D ⊆ ball 0 ((r+R)/2) ∧
      ∃ φ, DiskMap φ D ∧ φ 0 = 0 ∧ ∀ z ∈ disk, g (φ z) = g 0 + ↑(r^2:ℝ)*z^2 := by
  let ε := min (R-r) (B-R) / 4
  have v : 0 < ε := div_pos (lt_min (sub_pos.mpr q) (sub_pos.mpr l)) (by norm_num)
  have t : 4*ε ≤ R-r := by unfold ε;linarith [min_le_left (R-r) (B-R)]
  have u : 4*ε ≤ B-R := by unfold ε;linarith [min_le_right (R-r) (B-R)]
  obtain ⟨δ,b,k⟩ := square (p.trans (q.trans l)) v
  refine ⟨δ,b,?_⟩
  intro g a d m
  obtain ⟨L,h,j,e⟩ := k g a d m
  have c := fun z i ↦ (e z i).2
  have i := injective l (by linarith : 2*ε < B-R) h c
  have y := cover p q l (by linarith : ε < R-r) h c
  obtain ⟨φ,w,o,s⟩ := invert p q (h.mono (ball_subset_ball l.le)) i y j
  have z : ball 0 R ∩ g ⁻¹' ball (g 0) (r^2) = ball 0 R ∩ L ⁻¹' ball 0 r := by
    ext x
    simp only [mem_inter_iff,mem_preimage]
    refine and_congr_right fun m ↦ ?_
    rw [mem_ball,dist_eq_norm,(e x (ball_subset_ball l.le m)).1,
      add_sub_cancel_left,norm_pow,mem_ball_zero_iff,sq_lt_sq₀ (norm_nonneg _) p.le]
  dsimp only
  rw [z]
  refine ⟨?_,φ,w,o,?_⟩
  · rintro x ⟨m,n⟩
    have a₁ := mem_ball_zero_iff.mp (show L x ∈ ball 0 r from n)
    apply mem_ball_zero_iff.mpr
    have a₂ := c x (ball_subset_ball l.le m)
    rw [norm_sub_rev] at a₂
    linarith [norm_sub_norm_le x (L x)]
  intro x m
  rw [(e _ (ball_subset_ball l.le (w.bij.mapsTo m).1)).1,s x m,mul_pow,Complex.ofReal_pow]

end Folding
end
end MandelbrotArea.Periods.Parapuzzle
