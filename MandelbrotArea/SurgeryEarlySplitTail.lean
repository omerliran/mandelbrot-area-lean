module

public import MandelbrotArea.SurgeryEarlySplitGain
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
# Every earlier visit at a gain excludes small complementary orbit values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace EarlySplit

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
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open WideFlat Gap.ContactsAtScale

public theorem tail (p : 0 < δ) (b : 1 ≤ B) (a : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n i j ℓ m : ℕ} {r : ℝ},
      c ∉ attracting → δ ≤ Contacts.gain c n → i+1+j = n → j ≤ m →
      Shield c m r B → ℓ < j → ‖critical ℓ c‖ ≤ A*r →
        r ≤ C*‖critical i c‖ := by
  let J := Span.scaleCost*A^2*B
  have u₀ := one_le_mul_of_one_le_of_one_le Span.scale_one (one_le_pow₀ a (n:=2))
  have k : 1 ≤ J := one_le_mul_of_one_le_of_one_le u₀ b
  obtain ⟨C,v,H⟩ := complementary_gain p k
  have z := one_le_mul_of_one_le_of_one_le b v
  refine ⟨B*C,z,?_⟩
  intro c n i j ℓ m r s e f l h o t
  obtain ⟨y,⟨d,g,w⟩,q⟩ := Span.first_root s ℓ
  have x (u) (b' : u ∈ zeros c j) : dist y c ≤ J*dist u c := by
    obtain ⟨t',a',b₀⟩ := b'
    have V := h u ⟨t',a'.trans l,b₀⟩
    have P := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) t 2)
      (zero_le_one.trans Span.scale_one)
    unfold J
    linarith only [q,P,mul_le_mul_of_nonneg_left V (zero_le_one.trans u₀)]
  have Y := H s e f (g.trans_lt o) w x
  have L := h y ⟨d,(g.trans o.le).trans l,w⟩
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans z) (norm_nonneg _))
  rw [mul_pow]
  linarith only [L,mul_le_mul_of_nonneg_left Y (zero_le_one.trans b),
    mul_le_mul_of_nonneg_right (le_self_pow₀ z (by decide : 2 ≠ 0)) (sq_nonneg ‖critical i c‖)]

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
