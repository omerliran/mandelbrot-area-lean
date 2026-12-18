module

public import MandelbrotArea.SurgeryMassLiftGain
public import MandelbrotArea.LocalCubicTargetFlat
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
# Derivative packing controls the full inverse derivative sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductFlat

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
open ShortLift MassLift LocalCubic.Target

variable {I : Finset ℕ}

@[expose] public def price (q : ℕ) (B : ℝ) := (q:ℝ)*(2*(64*B)^2)

public lemma mass (s : c ∉ attracting) (b : 1 ≤ B)
    (e : ∀ i ∈ I, i < q*m)
    (h : ∀ i ∈ I, ∀ j ∈ I, i < j → j-i < m →
      ‖dyn c i‖ ≤ B*dist (dyn c i) (dyn c j))
    (p : 0 < D) (v : ∀ i ∈ I, D ≤ ‖dyn c i‖) :
    (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ 2*price q B / D := by
  induction I using Finset.strongInductionOn generalizing D with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|a
    · simp only [Finset.sum_empty]
      unfold price
      positivity
    obtain ⟨k,z,w⟩ := I.exists_min_image (fun i ↦ ‖dyn c i‖) a
    let L := ‖dyn c k‖
    have l : 0 < L := norm_pos_iff.mpr (no_short_of_out s k).nonzero
    let f := fun i ↦ ‖dyn c i‖ ≤ 16*L
    let J := I.filter f
    let V := I.filter (fun i ↦ ¬f i)
    have u : V ⊂ I := by
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro d
      have c' : ¬ f k := (Finset.mem_filter.mp (d z)).2
      exact c' (show L ≤ 16*L by linarith only [l])
    have r : ∀ i ∈ V, 16*L ≤ ‖dyn c i‖ := fun i a ↦
      le_of_not_ge (Finset.mem_filter.mp a).2
    have Y := ih V u (fun i a ↦ e i (u.1 a))
      (fun i a j t ↦ h i (u.1 a) j (u.1 t)) (by positivity) r
    have X : (J.card:ℝ) ≤ price q B := by
      have t : ∀ i ∈ J, L ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ ((2:ℕ):ℝ)^4*L := by
        intro i a
        obtain ⟨x,y⟩ := Finset.mem_filter.mp a
        refine ⟨w i x,?_⟩
        norm_num
        exact y
      simpa only [price,Nat.cast_ofNat] using Grouping.blocks (N:=2) (z₀:=dyn c) l b t
        (fun i a ↦ e i (Finset.mem_filter.mp a).1)
        (fun i a j t ↦ h i (Finset.mem_filter.mp a).1 j (Finset.mem_filter.mp t).1)
    have Z : (∑ i ∈ J, ‖dyn c i‖⁻¹) ≤ price q B / L := by
      rw [div_eq_mul_inv]
      apply le_trans _ (mul_le_mul_of_nonneg_right X (inv_nonneg.mpr l.le))
      simpa only [Finset.sum_const,nsmul_eq_mul,one_div] using
        (Finset.sum_le_sum (s:=J) (fun i a ↦
          one_div_le_one_div_of_le l (w i (Finset.mem_filter.mp a).1)) :
          (∑ i ∈ J, 1 / ‖dyn c i‖) ≤ ∑ _i ∈ J, 1 / L)
    have H : 0 ≤ price q B := by unfold price; positivity
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*price q B) p
      (show D ≤ L from v k z))
    rw [← Finset.sum_filter_add_sum_filter_not I f]
    apply le_trans (add_le_add Z Y)
    field_simp
    linarith only [H]

end ProductFlat

end
end MandelbrotArea.Periods.Surgery
