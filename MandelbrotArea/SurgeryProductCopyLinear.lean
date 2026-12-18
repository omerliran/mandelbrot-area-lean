module

public import MandelbrotArea.SurgeryProductCopyWindow
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Complex displacement and derivative estimates on a wide disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductCopy

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct

public lemma estimate (p : 1 ≤ B) (d : 0 < r) (v : dist z c = r)
    (a : Differentiable ℂ g) (w : ‖g c‖ ≤ R)
    (h : ∀ x ∈ ball c (16*B*r), ‖g x‖ ≤ 2*R) :
    B*dist (g z) (g c) ≤ R := by
  have b := one_pos.trans_le p
  have u : 0 ≤ R := (norm_nonneg _).trans w
  have j : z ∈ ball c (16*B*r) := mem_ball.mpr (by
    linarith only [d,v,mul_le_mul_of_nonneg_right p d.le])
  have m : MapsTo g (ball c (16*B*r)) (closedBall (g c) (3*R)) := by
    intro x y
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [h x y,w])
  have t := Complex.dist_le_div_mul_dist_of_mapsTo_ball a.differentiableOn m j
  rw [v] at t
  field_simp at t
  linarith only [t,u]

public theorem linear (p : 1 ≤ B) (d : 0 < r) (v : dist z c = r)
    (a : AnalyticOnNhd ℂ f univ) (u : InjOn f (ball c (128*B*r))) :
    B*dist (deriv f z) (deriv f c) ≤ ‖deriv f c‖ ∧
    B*‖f z-f c-deriv f c*(z-c)‖ ≤ r*‖deriv f c‖ := by
  have W (x : ℂ) (h : x ∈ ball c (16*B*r)) :=
    physical_growth (a.mono (subset_univ _)) u
      (by linarith only [mem_ball.mp h] : 8*dist x c < 128*B*r)
  refine ⟨estimate p d v (fun x ↦ (a.deriv x (mem_univ _)).differentiableAt) le_rfl
    (fun x h ↦ (W x h).2),?_⟩
  have Y : Differentiable ℂ (dslope f c) :=
    fun x ↦ (a x (mem_univ _)).dslope.differentiableAt
  have h (x) (m : x ∈ ball c (16*B*r)) : ‖dslope f c x‖ ≤ 2*‖deriv f c‖ := by
    by_cases X : x = c
    · rw [X,dslope_same]
      linarith only [norm_nonneg (deriv f c)]
    apply le_of_mul_le_mul_right _ (dist_pos.mpr X)
    rw [dist_eq_norm x c,← norm_mul,mul_comm (dslope _ _ _),← smul_eq_mul,
      sub_smul_dslope,← dist_eq_norm,← dist_eq_norm]
    exact (W x m).1.trans_eq (by ring)
  have J := estimate p d v Y (by rw [dslope_same]) h
  rw [dslope_same,dist_eq_norm] at J
  have E : f z-f c-deriv f c*(z-c) = (dslope f c z-deriv f c)*(z-c) := by
    rw [sub_mul,mul_comm (dslope f c z),← smul_eq_mul (z-c),sub_smul_dslope]
  rw [E,norm_mul,← dist_eq_norm z c,v]
  linarith only [mul_le_mul_of_nonneg_right J d.le]

end ProductCopy

end
end MandelbrotArea.Periods.Surgery
