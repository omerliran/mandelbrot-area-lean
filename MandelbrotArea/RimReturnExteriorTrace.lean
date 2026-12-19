module

public import MandelbrotArea.RimReturnExteriorUniform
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
# A single exterior inverse carries a whole connected landing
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

public lemma open_image (h : CentralInverse c k R ψ) (d : IsOpen U)
    (m : U ⊆ ball (0:ℂ) R) : IsOpen (ψ '' U) := by
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨z,b,rfl⟩
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp d z b
  have y := (s.trans m)
  have t := norm_pos_iff.mpr (h.inj.deriv_ne_zero isOpen_ball (m b) (h.ana _ (m b)))
  exact ⟨r*‖deriv ψ z‖/4,by positivity,(koebe_quarter' (h.ana.mono y)
    (h.inj.mono y)).trans (image_mono s)⟩

public theorem trace (h : CentralInverse c k R ψ) (l : r < R)
    (p : IsPreconnected S) (m : z ∈ S) (a : ψ ((quad c)^[k] z) = z)
    (s : MapsTo ((quad c)^[k]) S (ball 0 r)) :
    ∀ x ∈ S, ψ ((quad c)^[k] x) = x := by
  have y : ball (0:ℂ) r ⊆ ball 0 R := ball_subset_ball l.le
  have b : closedBall (0:ℂ) r ⊆ ball 0 R := closedBall_subset_ball l
  have q := open_image h isOpen_ball y
  have t : closure (ψ '' ball (0:ℂ) r) ⊆ ψ '' closedBall 0 r :=
    closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image_of_continuousOn (h.ana.continuousOn.mono b)).isClosed
  have j : S ⊆ ψ '' ball 0 r := by
    apply p.subset_of_closure_inter_subset q ⟨z,m,_,s m,a⟩
    rintro x ⟨u,v⟩
    obtain ⟨y,w,rfl⟩ := t u
    have o := s v
    rw [h.inv _ (b w)] at o
    exact ⟨y,o,rfl⟩
  intro x w
  obtain ⟨t,u,rfl⟩ := j w
  rw [h.inv _ (y u)]

public lemma sheet (h : CentralInverse c k R ψ) :
    Sheet (fun z ↦ ψ ((R:ℂ)*z)) := by
  have t : MapsTo (fun z : ℂ ↦ (R:ℂ)*z) disk (ball 0 R) := by
    intro z m
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.pos.le]
    exact mul_lt_of_lt_one_right h.pos (mem_ball_zero_iff.mp m)
  exact ⟨fun z l ↦ (h.ana _ (t l)).comp (f:=fun z : ℂ ↦ (R:ℂ)*z)
    (analyticAt_const.mul analyticAt_id),fun _ b _ a e ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.pos.ne') (h.inj (t b) (t a) e)⟩

public lemma normalized (h : CentralInverse c k R ψ) (j : 0 < k) (l : 50*‖x‖ ≤ R) :
    ‖ψ x‖ ≤ 11/10*‖ψ 0‖ ∧ ‖ψ 0‖ ≤ 11/10*‖ψ x‖ := by
  let g := fun z ↦ ψ ((R:ℂ)*z)
  have y : 0 ∉ g '' disk := by
    rintro ⟨z,b,e⟩
    have p : (R:ℂ)*z ∈ ball (0:ℂ) R := by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.pos.le]
      exact mul_lt_of_lt_one_right h.pos (mem_ball_zero_iff.mp b)
    exact h.disjoint p j e
  have a : ‖x/(R:ℂ)‖ ≤ 1/50 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.pos.le,div_le_iff₀ h.pos]
    linarith only [l]
  have b := a.trans_lt (by norm_num : (1:ℝ)/50 < 1)
  have w : stretch ‖x/(R:ℂ)‖ ≤ (11:ℝ)/10 :=
    (stretch_mono (norm_nonneg _) a (by norm_num)).trans (by norm_num [stretch])
  have u := ((sheet h).outside y b).trans (mul_le_mul_of_nonneg_right w dist_nonneg)
  have v := ((sheet h).opposite y b).trans (mul_le_mul_of_nonneg_right w dist_nonneg)
  simpa only [mul_zero,dist_zero_right,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne')]
    using And.intro u v

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
