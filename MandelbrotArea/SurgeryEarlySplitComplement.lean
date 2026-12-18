module

public import MandelbrotArea.SurgeryEarlySplitHit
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
# Derivative comparison and size bound for the remaining return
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

public lemma complement (s : c ∉ attracting) (a : Hit c n j R g v)
    (l : i+1 = n-j) (p : 0 < η) (b : η ≤ 1-‖v‖) (t : δ ≤ 1/4)
    (w : δ*‖critical n c‖ ≤ R) (z : R ≤ 2*δ*‖critical n c‖) :
    η^2*δ*‖dyn c (i+1)‖ ≤ 512*‖critical n c‖*‖dyn c n‖ ∧
    η^2*‖critical i c‖ ≤ 32*‖critical n c‖ := by
  have u := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have f : R ≤ ‖critical n c‖ := by
    linarith only [z,mul_le_mul_of_nonneg_right t u.le,u]
  have X := floor s a p b w f
  have A := (Sweep.carry a l p b).1
  have U : η^2*δ*‖dyn c (i+1)‖ ≤ 512*‖critical n c‖*‖dyn c n‖ := by
    linarith only [mul_le_mul_of_nonneg_right X (show 0 ≤ η*‖dyn c (i+1)‖ by positivity),
      mul_le_mul_of_nonneg_left A u.le]
  refine ⟨U,?_⟩
  have J : ‖critical i c‖^2*η^2*‖dyn c n‖ ≤ 2*δ*‖critical n c‖*‖dyn c (i+1)‖ := by
    rw [Rescaling.critical_step]
    linarith only [mul_le_mul_of_nonneg_left (a.rate s l) (norm_nonneg (critical i c)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le b 2)
        (show 0 ≤ ‖critical i c‖^2*‖dyn c n‖ by positivity),
      mul_le_mul_of_nonneg_right z (show 0 ≤ ‖critical i c‖*‖dyn c i‖ by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short_of_out s n).nonzero)
  linarith only [mul_le_mul_of_nonneg_left U u.le,mul_le_mul_of_nonneg_left J (sq_nonneg η)]

public lemma speed (s : c ∉ attracting) (h : Shield c m ‖critical n c‖ B)
    (q : 1 ≤ B) (l : j ≤ m) (t : ‖critical j c‖ ≤ 2*‖critical n c‖) :
    ‖critical n c‖*‖dyn c j‖ ≤ 128*(B*Span.scaleCost)*B*4 := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have u : ‖critical j c‖^2 ≤ 4*‖critical n c‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) t 2]
  have v : PhaseTube.Scale c j (‖critical n c‖^2) B 4 :=
    ⟨sq_pos_of_pos p,q,by norm_num,fun _ ⟨i,w,e⟩ ↦ h _ ⟨i,w.trans l,e⟩,u⟩
  have y := v.slope s le_rfl u
  rwa [Real.sqrt_sq p.le] at y

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
