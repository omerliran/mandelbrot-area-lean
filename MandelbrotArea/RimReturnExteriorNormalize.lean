module

public import MandelbrotArea.RimReturnExteriorDouble
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Transport between the physical annulus and its normalized coordinate
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

@[expose] public def field (a v : ℂ) (ℋ : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ 2*a/z^2+v/z+ℋ z

public lemma zone_round (R r : ℝ) : QuadTransfer.Bands.zone r R =
    ball 0 R \ closedBall 0 r := by
  ext z
  simp only [QuadTransfer.Bands.zone,mem_ofPred_eq,mem_Ioo,Set.mem_sdiff,
    mem_ball_zero_iff,mem_closedBall_zero_iff,not_le,and_comm]

public lemma regular (h : Test.View u 0 F ℋ a v R) (a₀ : 0 < ‖z‖) (a₁ : ‖z‖ < R) :
    AnalyticAt ℂ (field a v ℋ) z := by
  have p := norm_pos_iff.mp a₀
  have t : AnalyticAt ℂ (fun z : ℂ ↦ z) z := analyticAt_id
  exact ((analyticAt_const.div (t.pow 2) (pow_ne_zero _ p)).add
    (analyticAt_const.div t p)).add (h.analytic _ (mem_ball_zero_iff.mpr a₁))

public lemma physical (p : u ≠ 0) (h : Test.View u 0 F ℋ a v R) :
    AnalyticOnNhd ℂ F (QuadTransfer.Bands.zone ‖u‖ (R*‖u‖)) := by
  have y := norm_pos_iff.mpr p
  have d (w : ℂ) (m : w ∈ QuadTransfer.Bands.zone ‖u‖ (R*‖u‖)) :
      w/u ∈ QuadTransfer.Bands.zone 1 R := by
    change ‖w/u‖ ∈ Ioo _ _
    rw [norm_div,mem_Ioo,lt_div_iff₀ y,one_mul,div_lt_iff₀ y]
    exact m
  intro z m
  have q := d _ m
  have j : AnalyticAt ℂ (fun x : ℂ ↦ x/u) z := analyticAt_id.div_const
  have b := (regular h (zero_lt_one.trans q.1) q.2).comp (f:=fun x : ℂ ↦ x/u) j
  apply (b.div_const (c:=u^2)).congr
  have w : IsOpen (QuadTransfer.Bands.zone ‖u‖ (R*‖u‖)) :=
    isOpen_Ioo.preimage continuous_norm
  filter_upwards [w.mem_nhds m] with x t
  have e := h.formula _ (d _ t)
  rw [mul_div_cancel₀ _ p,mul_zero,sub_zero] at e
  change (2*a/(x/u)^2+v/(x/u)+ℋ (x/u))/u^2 = F x
  rw [← e,mul_div_cancel_left₀ _ (pow_ne_zero _ p)]

public lemma normalized (p : u ≠ 0) (h : Test.View u 0 F ℋ a v T) (d : R ≤ T) :
    (∫ z in ball 0 (R*‖u‖) \ closedBall 0 ‖u‖, ‖F z‖) =
      ∫ z in QuadTransfer.Bands.zone 1 R, ‖field a v ℋ z‖ := by
  have e := area_dilate p 1 R (fun z ↦ ‖F z‖)
  rw [mul_one,mul_comm ‖u‖ R,zone_round,← integral_const_mul] at e
  apply e.trans
  refine setIntegral_congr_fun (zone_measurable _ _) ?_
  intro z m
  have j := h.formula _ (zone_mono le_rfl d m)
  rw [mul_zero,sub_zero] at j
  change ‖u‖^2 * ‖F (u*z)‖ = ‖field a v ℋ z‖
  rw [← norm_pow,← norm_mul,j]
  rfl

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
