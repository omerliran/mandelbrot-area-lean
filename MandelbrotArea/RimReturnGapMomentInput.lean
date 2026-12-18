module

public import MandelbrotArea.RimReturnGapMomentTube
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
# Regularity of the pulled-back reciprocal displacement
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
namespace ReverseMoment
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma terminal (h : Hit c n m R g v) (t : x ∈ Renorm.disk) :
    offset c (n-m) n (g x) = (R:ℂ)*x / dyn c n := by
  rw [offset,Nat.sub_sub_self h.prior.le,h.chart.solves _ t,add_sub_cancel_left]

public lemma input (s : c ∉ attracting) (h : Hit c n m R g v)
    (u : n-m ≤ q) (r : q ≤ n) (t : x ∈ Renorm.disk) (a : x ≠ 0) :
    offset c (n-m) q (g x) ≠ 0 := by
  intro d
  obtain ⟨W,V,_⟩ := through h u r
  rw [offset,div_eq_zero_iff] at d
  have E := W.solves x t
  rw [comp_apply,sub_eq_zero.mp (d.resolve_right (Signed.regular s q)),
    critical_eq,← iterate_add_apply,Nat.sub_add_cancel r,← critical_eq] at E
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h.chart.pos.ne') a
    (add_left_cancel (a:=critical n c) (E.symm.trans (add_zero _).symm))

public lemma away (s : c ∉ attracting) (h : Hit c n m R g v) (e : 0 < δ)
    (u : n-m ≤ q) (r : q ≤ n) (t : ‖x‖ ≤ 1-δ) (a : x ≠ 0)
    (b : 16*squares c q n ≤ (δ^2 * ‖dyn c n‖ / R)^2) :
    dyn c n / ((R:ℂ)*x) + tail c q n ≠ 0 := by
  let ε := δ^2 * ‖dyn c n‖ / R
  have p : 0 < ε := div_pos (mul_pos (pow_pos e _) (norm_pos_iff.mpr (Signed.regular s n)))
    h.chart.pos
  have T : x ∈ Renorm.disk := mem_ball_zero_iff.mpr (by linarith only [t,e])
  have D := input s h u r T a
  obtain ⟨_,U⟩ := chain s p u r b D (fun _ k l ↦ tube s h e (u.trans k) l.le t)
  rw [terminal h T,inv_div] at U
  intro J
  rw [J,zero_sub,norm_neg,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr D)] at U
  have F := tube s h e u r t
  change ‖offset c (n-m) q (g x)‖ * ε ≤ 1 at F
  change 16*squares c q n ≤ ε^2 at b
  linarith only [show 0 < ε^2 from pow_pos p 2,
    mul_le_mul_of_nonneg_left F (sq_nonneg ε),
    mul_le_mul_of_nonneg_left U p.le,
    mul_le_mul_of_nonneg_left b (mul_nonneg (norm_nonneg (offset c (n-m) q (g x))) p.le)]

end ReverseMoment
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
