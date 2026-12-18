module

public import MandelbrotArea.SurgeryEarlySplitCap
public import MandelbrotArea.LocalCubicReturn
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
# A short low-derivative visit keeps the reflected point at a definite radius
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

public lemma lower (s : c ∉ attracting) (b : 1 ≤ B)
    (h : Shield c m r B) (l : i ≤ n)
    (v : ((n:ℝ)+1)^3*‖dyn c (i+1)‖ ≤ ((m:ℝ)+1)^3/8192) :
    r ≤ 16*(B*Span.scaleCost)*‖critical i c‖ := by
  have d : 4096*‖dyn c (i+1)‖ < ((↑(m+1:ℕ):ℝ)/(i+1))^3 := by
    rw [Nat.cast_add,Nat.cast_one,div_pow,lt_div_iff₀ (by positivity)]
    have q : ((i:ℝ)+1)^3 ≤ ((n:ℝ)+1)^3 := by gcongr
    linarith only [v,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c (i+1))),
      show 0 < ((m:ℝ)+1)^3 by positivity]
  obtain ⟨j,w,F⟩ := LocalCubic.early (no_short_of_out s _) (Nat.succ_pos _) d
  linarith only [h.lower s b (show j ≤ m by omega),mul_le_mul_of_nonneg_left F.le
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le b Span.scale_one))]

public lemma reflected (s : c ∉ attracting) (b : 1 ≤ B)
    (h : Shield c m ‖critical n c‖ B)
    (l : Witness c n j i T δ γ) (g : 0 < γ)
    (v : ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ≤ (γ/8192)*((m:ℝ)+1)^3) :
    ‖critical n c‖ ≤ 16*(B*Span.scaleCost)*‖critical i c‖ := by
  have a := l.split.time
  apply lower s b h (show i ≤ n by omega)
  apply le_of_mul_le_mul_left _ g
  linarith only [v,mul_le_mul_of_nonneg_left l.split.upper
    (show 0 ≤ ((n:ℝ)+1)^3 by positivity)]

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
