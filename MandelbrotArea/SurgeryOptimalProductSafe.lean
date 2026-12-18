module

public import MandelbrotArea.SurgeryOptimalProductRetreat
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
# Extending the clearance to include the exact prefix length
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OptimalProduct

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

public lemma Best.minimum (s : c ∉ attracting) (h : Best c n i j L) (v : 1 ≤ L)
    (u : k ≤ j) : ‖critical j c‖ ≤ ‖critical k c‖ := by
  have r := h i k (by omega)
  unfold score amount at r
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  exact le_of_mul_le_mul_right
    (le_of_mul_le_mul_left (le_of_add_le_add_left r) (one_pos.trans_le v))
    (norm_pos_iff.mpr (no_short_of_out s i).nonzero)

public theorem Best.inclusive (s : c ∉ attracting) (h : Best c n i j L) (v : 1 ≤ L)
    (u : i ≤ j) (a : ‖dyn c (i+1)‖ ≤ 1) :
    ∀ y ∈ zeros c i, ‖critical j c‖^2 ≤ 160000*dist y c := by
  rintro y ⟨r,k,e⟩
  rcases k.eq_or_lt with g|k
  · subst r
    obtain ⟨f,F,t,l⟩ := h.disk s v
    have R : amount c i j/40000 ≤ ‖critical i c‖ := by
      rw [critical_step] at a
      unfold amount
      linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg (critical i c)),
        norm_nonneg (critical i c),mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (h.minimum s v u) 2) (norm_nonneg (dyn c i))]
    have Y : y ∉ f '' Renorm.disk := by
      rintro ⟨z,g,rfl⟩
      have D := F.solves z g
      rw [e] at D
      have E : dist 0 (critical i c) < amount c i j/40000 := by
        rw [D,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg F.pos.le]
        exact mul_lt_of_lt_one_right F.pos (mem_ball_zero_iff.mp g)
      rw [dist_zero_left] at E
      exact E.not_ge R
    have H := (show MandelbrotArea.Univalent.Sheet f from ⟨F.ana,F.inj⟩).quarter Y
    rw [t,dist_comm] at H
    linarith only [l,H]
  exact h.safe s v k e

end OptimalProduct

end
end MandelbrotArea.Periods.Surgery
