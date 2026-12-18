module

public import MandelbrotArea.SurgeryProductCopyReserve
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
# The long second index forces an expanding copy inside the first half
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

public theorem alternative (p : 0 < δ) (a : Span.scaleCost ≤ A) (w : 2 ≤ H)
    (t : 1 ≤ T) (b : 1 ≤ B) (d : 0 < D) (q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ∃ i j, 2*(i+j)+1 < n ∧ Short c n i j A H C ∧
          (q*(j+1) ≤ n+1 ∨
            (i < j ∧ (∀ k ≤ i, T*‖critical j c‖ < ‖critical k c‖) ∧
              Replica c i j B ∧ Small c n i j A)) := by
  obtain ⟨F,f,g⟩ := scan p b q u
  let X := max T (12800000*B)
  have x : 1 ≤ X := t.trans (le_max_left _ _)
  have y := one_le_mul_of_one_le_of_one_le x f
  obtain ⟨K,l,r⟩ := retreat p
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 160000) (one_le_pow₀ (n:=2) y)) q u
  let M := max (A*(K*(X*F))^2) (max (2*D*Span.scaleCost)
    (max (100000*(128*B)*F^2) (512*A*F^3)))
  have k := one_pos.trans_le (Span.scale_one.trans a)
  have L : A*(K*(X*F))^2 ≤ M := le_max_left _ _
  have m : A ≤ M := (le_mul_of_one_le_right k.le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le l y))).trans L
  have V : 2*D*Span.scaleCost ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have W : 100000*(128*B)*F^2 ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have P : 512*A*F^3 ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨C,v,G⟩ := OptimalProduct.obstruction p (a.trans m) w
  refine ⟨C,v,?_⟩
  intro c s z
  filter_upwards [G s z d,g s.2 z,r s.2 z,relative (B:=D) s z p v one_pos] with n Z U Y R
  intro E h
  obtain ⟨i,j,e,I,J⟩ := Z E h
  have J' := one_le_mul_of_one_le_of_one_le v ((Span.scale_one.trans a).trans m)
  have r' := R E h I.witness
  rw [one_mul] at r'
  have D' := weak s.2 I.witness r'.le E V
  by_cases Q : ∃ h ≤ i, h ≤ j ∧ ‖critical h c‖ ≤ X*F*‖critical j c‖
  · obtain ⟨h',s₀,s₁,o⟩ := Q
    obtain ⟨z',E',z'',Q'⟩ := Y h h' (by omega) (protect s.2 J J' s₀ s₁ D' o)
    have A' : ‖critical z' c‖ ≤ K*(X*F)*‖critical j c‖ :=
      Q'.trans ((mul_le_mul_of_nonneg_left o (zero_le_one.trans l)).trans_eq (mul_assoc _ _ _).symm)
    exact ⟨i,z',by omega,replace I (E'.trans s₁) k A' L,Or.inl z''⟩
  have j' : i < j := lt_of_not_ge fun a ↦
    Q ⟨j,a,le_rfl,le_mul_of_one_le_left (norm_nonneg _) y⟩
  push Not at Q
  obtain ⟨m',u',g',o'⟩ := U h j (by omega)
  have L' : A*F^2 ≤ M := by
    apply le_trans _ L
    apply mul_le_mul_of_nonneg_left _ k.le
    exact pow_le_pow_left₀ (zero_le_one.trans f)
      ((le_mul_of_one_le_left (zero_le_one.trans f) x).trans
        (le_mul_of_one_le_left (zero_le_one.trans y) l)) 2
  refine ⟨i,m',by omega,replace I u' k g' L',?_⟩
  rcases o' with o|o
  · exact Or.inl o
  have W' := W.trans (le_mul_of_one_le_left (k.le.trans m) v)
  obtain ⟨e₀,e₁,e₂⟩ := reserve s.2 t b (le_refl X) g' J J' W'
    (fun k h' ↦ Q k h' (h'.trans j'.le)) o
  exact Or.inr ⟨e₀,e₁,e₂,small s.2 k f b I.witness u' g' J J' e₂ P⟩

end ProductCopy

end
end MandelbrotArea.Periods.Surgery
