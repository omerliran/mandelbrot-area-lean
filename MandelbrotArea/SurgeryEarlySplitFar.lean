module

public import MandelbrotArea.SurgeryEarlySplitPair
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
# Uniform exclusion of smaller complementary values after a weak visit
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

public lemma Pair.prefix (s : c ∉ attracting) (l : Pair c n i j k T η ε)
    (b : ε ≤ 1/4096) :
    ∃ h < j, ‖critical h c‖ ≤ 32*‖critical n c‖ := by
  obtain ⟨h,t,o⟩ := LocalCubic.early (no_short_of_out s (j+1)) (Nat.succ_pos j)
    (by rw [Nat.cast_succ,div_self (by positivity),one_pow]
        linarith only [l.hit.cap,b])
  have D := dist_triangle (critical j c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at D
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  exact ⟨h,by omega,by linarith only [o,D,l.left,mul_le_mul_of_nonneg_right b P.le,P]⟩

public theorem far (p : 0 < δ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n i j k m : ℕ} {T η ε : ℝ},
      c ∉ attracting → δ ≤ Contacts.gain c n → Shield c m ‖critical n c‖ B →
      Pair c n i j k T η ε → ε ≤ 1/4096 →
        ∀ ℓ : ℕ, j ≤ ℓ → ℓ ≤ m → ℓ < n →
          ‖critical n c‖ ≤ C*‖critical (n-ℓ-1) c‖ := by
  obtain ⟨C,o,F⟩ := tail p b (by norm_num : (1:ℝ) ≤ 32)
  refine ⟨C,o,?_⟩
  intro c n i j k m T η ε s g h t z ℓ a f q
  obtain ⟨u,v,w⟩ := t.prefix s z
  exact F s g (by omega : n-ℓ-1+1+ℓ=n) f h (v.trans_le a) w

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
