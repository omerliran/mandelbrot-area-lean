module

public import MandelbrotArea.SurgeryMassLiftLift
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
# A single weighted test for all earlier critical values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassLift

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
open ShortLift

@[expose] public def Bound (c y : ℂ) (n m : ℕ) (r T : ℝ) :=
  ∀ k < m, r * spend c y T n ≤ ‖critical k c‖^2

public lemma Bound.mono (h : Bound c y n m r T) (p : t ≤ r) :
    Bound c y n m t T := fun k u ↦
  (mul_le_mul_of_nonneg_right p (nonneg _ _ _ _)).trans (h k u)

public theorem Bound.rule (h : Bound c y n m r T)
    (s : c ∉ attracting) (v : 0 < m) (p : 0 < L)
    (a : 32*L ≤ r) (d : dist x y + L ≤ T) :
    ∃ A, Paid c x n m A L := by
  obtain ⟨k,u,g⟩ := (Finset.range m).exists_min_image
    (fun k ↦ ‖critical k c‖) (Finset.nonempty_range_iff.mpr v.ne')
  have z := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s k))
  refine ⟨8*L/‖critical k c‖^2,by positivity,?_,?_⟩
  · intro l b
    have t := pow_le_pow_left₀ (norm_nonneg _) (g l (Finset.mem_range.mpr b)) 2
    rw [div_mul_eq_mul_div,lt_div_iff₀ z]
    linarith only [mul_le_mul_of_nonneg_left t p.le,mul_pos p z]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ z]
  linarith only [mul_le_mul_of_nonneg_left (center (c:=c) (n:=n) d) p.le,
    mul_le_mul_of_nonneg_right a (nonneg c y T n),h k (Finset.mem_range.mp u)]

end MassLift

end
end MandelbrotArea.Periods.Surgery
