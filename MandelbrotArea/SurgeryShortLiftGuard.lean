module

public import MandelbrotArea.SurgeryShortLiftControl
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
# An initial product test with local derivative expansion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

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

public structure Guard (c y : ℂ) (n m : ℕ) (r T : ℝ) : Prop where
  cost : ∀ i < n, dist (critical i c) y ≤ T →
    ∀ k < m, r ≤ ‖critical k c‖^2*‖dyn c i‖
  growth : ∀ i j, i < j → j < n → j < i+m →
    dist (critical i c) y ≤ T → dist (critical j c) y ≤ T → 2*‖dyn c i‖ ≤ ‖dyn c j‖

public lemma Guard.mono (h : Guard c y n m r T) (u : t ≤ r) :
    Guard c y n m t T :=
  ⟨fun i a b k l ↦ u.trans (h.cost i a b k l),h.growth⟩

public theorem Guard.rule (h : Guard c y n m r T)
    (s : c ∉ attracting) (v : 0 < m) (p : 0 < L)
    (a : 32*L ≤ r) (d : dist x y + L ≤ T) :
    ∃ A, Rule c x n m A L := by
  obtain ⟨k,u,g⟩ := (Finset.range m).exists_min_image
    (fun k ↦ ‖critical k c‖) (Finset.nonempty_range_iff.mpr v.ne')
  have z := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s k))
  have w : 0 < 4*‖critical k c‖^2 := by positivity
  have F (i) (l : dist (critical i c) x < L) : dist (critical i c) y ≤ T := by
    linarith only [dist_triangle (critical i c) x y,d,l]
  refine ⟨r/(4*‖critical k c‖^2),?_,?_,?_⟩
  · intro l b
    have t := pow_le_pow_left₀ (norm_nonneg _) (g l (Finset.mem_range.mpr b)) 2
    rw [div_mul_eq_mul_div,lt_div_iff₀ w]
    linarith only [mul_le_mul_of_nonneg_left t (by linarith only [p,a] : 0 ≤ r),
      mul_le_mul_of_nonneg_right a z.le,mul_pos p z]
  · intro i l b
    rw [← mul_div_assoc,div_le_iff₀ w]
    linarith only [h.cost _ l (F _ b) k (Finset.mem_range.mp u)]
  exact fun i j z v t a b ↦ h.growth i j z v t (F _ a) (F _ b)

end ShortLift

end
end MandelbrotArea.Periods.Surgery
