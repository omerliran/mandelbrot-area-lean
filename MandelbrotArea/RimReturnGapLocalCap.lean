module

public import MandelbrotArea.RimReturnGapLeapGain
public import MandelbrotArea.RescaleLocalBound
import Ray.Analytic.Log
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
# A bounded target suffices for a derivative floor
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
variable {d e b₀ H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

/-- The lower bound only applies where both value and derivative
remain bounded. The cutoff in the target is independent of the map. -/
public structure Capped (f : ℂ → ℂ) (c : ℂ) (A : ℝ) : Prop where
  large : 10 ≤ A
  ana : AnalyticOnNhd ℂ f univ
  value : ‖f c‖ ≤ 1
  initial : ‖deriv f c‖ ≤ Real.exp (-A)
  product : ∀ z ∈ Rescaling.Growth.small f c, ‖f z‖ ≤ A →
    Real.exp (-5*A) ≤ ‖deriv f z‖ * (1+‖f z‖)

@[expose] public def zone (f : ℂ → ℂ) (c : ℂ) (A : ℝ) :=
  Rescaling.Growth.small f c ∩ {z | ‖f z‖ ≤ A}

namespace Capped
variable (h : Capped f c A)
include h

public lemma center : c ∈ zone f c A :=
  ⟨⟨mem_closedBall_self zero_le_one,h.initial.trans
    (Real.exp_le_one_iff.mpr (by linarith only [h.large]))⟩,h.value.trans
      (by linarith only [h.large])⟩

public lemma compact_zone : IsCompact (zone f c A) :=
  (Rescaling.Growth.compact h.ana).inter_right
    (isClosed_le (continuous_iff_continuousAt.mpr
      (fun z ↦ (h.ana z (mem_univ z)).continuousAt.norm)) continuous_const)

public lemma pos (v : z ∈ zone f c A) : 0 < ‖deriv f z‖ :=
  pos_of_mul_pos_left ((Real.exp_pos _).trans_le (h.product z v.1 v.2)) (by positivity)

public lemma boundary (d : Obstacle c (Rescaling.Growth.small f c) Rescaling.Growth.step g n) (H : ℝ) :
    ∃ z ∈ zone f c A, Rescaling.Growth.score f g c H c ≤ Rescaling.Growth.score f g c H z ∧
      (dist z c = 1 ∨ ‖deriv f z‖ = 1 ∨ ‖f z‖ = A) := by
  have a : ContinuousOn (Rescaling.Growth.score f g c H) (zone f c A) := by
    have t := h.ana.mono (subset_univ (zone f c A))
    have u := t.deriv.continuousOn.norm.log (fun z i ↦ (h.pos i).ne')
    have v := (d.ana.mono (subset_univ (zone f c A))).continuousOn.norm.log
      (fun z i ↦ (norm_pos_iff.mpr (d.off z i.1)).ne')
    exact ((u.neg.sub (continuousOn_const.mul v)).add
      ((continuous_id.dist continuous_const).continuousOn.pow 2)).sub
        (t.continuousOn.norm.pow 2)
  obtain ⟨z,k,r⟩ := h.compact_zone.exists_isMaxOn ⟨c,h.center⟩ a
  refine ⟨z,k,r h.center,?_⟩
  by_contra! e
  have b := lt_of_le_of_ne (mem_closedBall.mp k.1.1) e.1
  have w := lt_of_le_of_ne (show ‖deriv f z‖ ≤ 1 from k.1.2) e.2.1
  have j := lt_of_le_of_ne (show ‖f z‖ ≤ A from k.2) e.2.2
  have p : zone f c A ∈ 𝓝 z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr b),
      (h.ana _ (mem_univ z)).deriv.continuousAt.norm.eventually (gt_mem_nhds w),
      (h.ana _ (mem_univ z)).continuousAt.norm.eventually (gt_mem_nhds j)] with u v t o
    exact ⟨⟨ball_subset_closedBall v,le_of_lt t⟩,le_of_lt o⟩
  exact Rescaling.Growth.interior (h.ana z (mem_univ _)) w (norm_pos_iff.mp (h.pos k))
    (d.ana z (mem_univ _)) (d.off z k.1) (r.isLocalMax p)

end Capped

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
