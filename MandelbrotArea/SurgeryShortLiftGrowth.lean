module

public import MandelbrotArea.SurgeryShortLiftLift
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
# Two visits near zero less than one block apart force derivative growth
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

public lemma rise (s : c ∉ attracting) (p : 0 < L) (l : i < j) (k : j < i+m)
    (g : ∀ r < m, 16*L ≤ ‖critical r c‖)
    (a : ‖critical i c‖ ≤ 2*L) (b : ‖critical j c‖ ≤ 2*L) :
    2*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  by_contra! u
  let F := ‖deriv ((quad c)^[j-(i+1)]) (critical (i+1) c)‖
  have D : ‖dyn c j‖ = F * (2*‖critical i c‖*‖dyn c i‖) := by
    unfold F
    rw [← critical_step,← norm_mul,← dyn_add,Nat.sub_add_cancel l]
  have W : F*‖critical i c‖ < 1 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c i))
    linarith only [D,u]
  have y : 4*dist (critical (i+1) c) c*F < 10*L := by
    rw [Gap.square_distance]
    linarith only [mul_lt_mul_of_pos_right W
      (norm_pos_iff.mpr (LocalSize.no_zero s i)),a,p]
  have e : (quad c)^[j-(i+1)] (critical (i+1) c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]
  obtain ⟨r,v,h⟩ := terminal_near (by positivity) e y
  have d := dist_triangle (critical r c) (critical j c) 0
  rw [dist_zero_right,dist_zero_right] at d
  linarith only [h,p,b,d,g r (by omega)]

public lemma floor (s : c ∉ attracting) (p : 0 < L) (v : i < n)
    (w : n ≤ q*m) (t : 0 < q)
    (g : ∀ r < m, 32*L ≤ ‖critical r c‖)
    (a : ‖critical i c‖ ≤ 2*L) :
    4*(1/(65536*(q:ℝ)^3*L)) ≤ ‖dyn c i‖ := by
  have t' : 0 < (q:ℝ) := by exact_mod_cast t
  have e : 1 ≤ 4096*(q:ℝ)^3*‖dyn c (i+1)‖ := by
    by_contra! z
    obtain ⟨x,h,l⟩ := LocalCubic.fraction (no_short_of_out s _) t z
    have u : x+1 < m := Nat.lt_of_mul_lt_mul_left (h.trans_le (v.trans_le w))
    linarith only [l,a,g x (by omega)]
  rw [critical_step] at e
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [e,mul_le_mul_of_nonneg_right a
    (show 0 ≤ (q:ℝ)^3*‖dyn c i‖ by positivity)]

end ShortLift

end
end MandelbrotArea.Periods.Surgery
