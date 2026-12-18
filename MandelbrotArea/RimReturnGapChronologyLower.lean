module

public import MandelbrotArea.RimReturnGapChronologySpace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# The projected radius at the critical value controls deep cuts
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace Chronology
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

open Complex

public lemma lift_slope (t : Projection c S F)
    (a : AnalyticOnNhd ℂ g Renorm.disk) (b : g 0 = c) (m : MapsTo g Renorm.disk S) :
    ‖deriv g 0‖ ≤ ‖deriv F 0‖ := by
  obtain ⟨f,p,w⟩ := t.lifts g a b m
  have E : F ∘ f =ᶠ[𝓝 0] g := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z u using w z u
  have H := E.deriv_eq
  rw [deriv_comp _ (t.ana _ (p.into origin)).differentiableAt
    (p.ana _ origin).differentiableAt,p.zero] at H
  rw [← H,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) p.slope

public lemma cut_size (t : Strip c n (i+1) R g) (p : 0 < R) (q : 0 < ρ)
    (P : Projection c (punctures c R ρ (n-(i+1))) F)
    (e : v ∈ Renorm.disk) (d : g v = c) :
    ‖critical i c‖^2 * (1-‖v‖)^2 ≤ ‖deriv F 0‖*‖v‖ := by
  have x := mem_ball_zero_iff.mp e
  have U := mapsTo_mobius x
  obtain ⟨a,j⟩ := Recurrence.turn t.ana t.inj e
  have V := lift_slope P a (by rw [comp_apply,mobius_zero,d]) ((t.maps_into p q).comp U)
  have W := Univalent.growth a j x
  rw [comp_apply,mobius_self,comp_apply,mobius_zero,d,t.toDomain.equation,quad,
    add_sub_cancel_right,norm_pow,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr x))] at W
  exact W.trans (mul_le_mul_of_nonneg_right V (norm_nonneg _))

public lemma cut_floor (s : c ∉ attracting) (b : 1 ≤ B)
    (h : Shielded c n B) (t : Strip c n (i+1) R g) (p : 0 < R)
    (P : Projection c (punctures c R (‖critical n c‖^2/B) (n-(i+1))) F)
    (a : 1 ≤ A) (l : ‖deriv F 0‖ ≤ A*(‖critical n c‖^2/B))
    (e : v ∈ Renorm.disk) (d : g v = c) :
    1 ≤ 4*scaleCost*A*‖v‖ := by
  have x := one_pos.trans_le b
  have z := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have y := one_pos.trans_le a
  have o := one_pos.trans_le scale_one
  rcases le_total (1/2:ℝ) ‖v‖ with V|V
  · linarith only [mul_le_mul_of_nonneg_left V (by positivity : 0 ≤ 4*scaleCost*A),
      one_le_mul_of_one_le_of_one_le scale_one a]
  have q : 0 < ‖critical n c‖^2/B := by positivity
  obtain ⟨w,⟨j,u,r⟩,L⟩ := first_root s i
  have Y : ‖critical n c‖^2/B ≤ scaleCost*‖critical i c‖^2 := by
    apply le_trans _ L
    rw [div_le_iff₀ x,mul_comm]
    exact h j (u.trans ((Nat.le_succ _).trans t.before)) w r
  have Z := (cut_size t p q P e d).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
  apply le_of_mul_le_mul_right _ q
  linarith only [mul_le_mul_of_nonneg_right Y
      (show 0 ≤ (1-‖v‖)^2 by positivity),mul_le_mul_of_nonneg_left Z o.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ 4*(1-‖v‖)^2 by nlinarith only [V]) q.le]

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
