module

public import MandelbrotArea.SurgeryEarlySplitTail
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
# Upper bound for an early landing from the distance to its complementary mark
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

public theorem cap (b : 1 ≤ B) (a : 1 ≤ A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n i j m : ℕ} {T δ γ : ℝ},
      c ∉ attracting → Shield c m ‖critical n c‖ B → j < m →
      δ ≤ 1/4 → Witness c n j i T δ γ → ‖critical n c‖ ≤ A*‖critical i c‖ →
        ‖dyn c (j+1)‖ ≤ K*δ := by
  obtain ⟨σ,p,q,G⟩ := core b
  let u := σ/(8*A+8*σ)
  have a₀ := one_pos.trans_le a
  have z : 0 < u := by unfold u; positivity
  have t : u*(8*A+8*σ) = σ := div_mul_cancel₀ _ (by positivity)
  have R : u*A ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 8*A+8*σ by positivity)
    rw [mul_right_comm,t]
    linarith only [mul_le_mul_of_nonneg_right q a₀.le,p,a₀]
  have U : 8*u ≤ σ := by
    linarith only [t,mul_pos z p,mul_le_mul_of_nonneg_left a z.le]
  let K := 1+64/u^2
  have o : 1 ≤ K := by unfold K; linarith only [show 0 < 64/u^2 by positivity]
  refine ⟨K,o,?_⟩
  intro c n i j m T δ γ s sh l d h y
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have W := dist_triangle (critical j c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at W
  have L : ‖critical j c‖ ≤ 2*‖critical n c‖ := by
    linarith only [W,h.close,mul_le_mul_of_nonneg_right d r.le,r]
  obtain ⟨k,_,H,F⟩ := G s r sh
  obtain ⟨ρ,g,v,P,_,_,w⟩ := h.landing
  have V : (u*‖critical n c‖)^2 ≤ dist (g 0) c := by
    rw [P.base,← h.split.time,square_distance]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_left y z.le,
        mul_le_mul_of_nonneg_right R (norm_nonneg (critical i c))]) _
  have Q : 2*(u*‖critical n c‖)^2 ≤ (σ*‖critical n c‖)^2/4 := by
    linarith only [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right U r.le) 2,
      sq_nonneg (u*‖critical n c‖)]
  have I := H.clear.injective (F j l (by linarith only [L,r])).le
  have X := (Rescaling.crossing P.chart ⟨v,P.inside,P.reaches⟩
    (show 0 < (u*‖critical n c‖)^2 by positivity) (I.mono (ball_subset_ball Q)) V).2
  have D : 0 < δ := by
    by_contra! e
    linarith only [w,P.chart.pos,mul_nonpos_of_nonpos_of_nonneg e r.le]
  have Y : K*u^2 = u^2+64 := by unfold K; field_simp
  rw [Rescaling.critical_step]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos z)
  apply le_of_mul_le_mul_left _ r
  linarith only [X,w,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right L (norm_nonneg (dyn c j)))
    (show 0 ≤ u^2*‖critical n c‖ by positivity),
    congrArg (fun x : ℝ ↦ x*(δ*‖critical n c‖)) Y,
    show 0 < u^2*δ*‖critical n c‖ by positivity]

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
