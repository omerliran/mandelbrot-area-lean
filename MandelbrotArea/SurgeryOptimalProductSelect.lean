module

public import MandelbrotArea.SurgeryHalfProductGain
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
# Selecting one pair by minimizing a weighted distance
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

@[expose] public def amount (c : ℂ) (i j : ℕ) := ‖critical j c‖^2*‖dyn c i‖

@[expose] public def score (c : ℂ) (n : ℕ) (L : ℝ) (i j : ℕ) :=
  dist (critical i c) (critical n c) + L*amount c i j

@[expose] public def Best (c : ℂ) (n i j : ℕ) (L : ℝ) :=
  ∀ a b, a+b ≤ i+j → score c n L i j ≤ score c n L a b

public lemma positive (s : c ∉ attracting) (i j : ℕ) : 0 < amount c i j :=
  mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s j)))
    (norm_pos_iff.mpr (no_short_of_out s i).nonzero)

public theorem pick (c : ℂ) (n p q : ℕ) (L : ℝ) :
    ∃ i j, i+j ≤ p+q ∧ Best c n i j L ∧ score c n L i j ≤ score c n L p q := by
  let I := Finset.range (p+q+1)
  let S := (I ×ˢ I).filter fun e : ℕ × ℕ ↦ e.1+e.2 ≤ p+q
  have u (i j) (l : i+j ≤ p+q) : (i,j) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩,l⟩
  obtain ⟨⟨i,j⟩,h,Y⟩ := S.exists_min_image (fun e ↦ score c n L e.1 e.2) ⟨_,u _ _ le_rfl⟩
  have t : i+j ≤ p+q := (Finset.mem_filter.mp h).2
  exact ⟨i,j,t,fun _ _ g ↦ Y _ (u _ _ (g.trans t)),Y _ (u p q le_rfl)⟩

end OptimalProduct

end
end MandelbrotArea.Periods.Surgery
