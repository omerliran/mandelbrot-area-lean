module

public import MandelbrotArea.RimReturnGapVisitWindow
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
# A later contact viewed through an earlier inverse branch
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma Hit.matching (h : Hit c n i R g v) (u : Hit c n j r F w)
    (l : i < j) :
    ∃ x ∈ Renorm.disk, g x = critical (j-i) c ∧
      R*‖x‖ = dist (critical j c) (critical n c) := by
  have b := u.interior.trans_le ((h.order u l).trans h.interior.le)
  have W := Backward.through u.chart l.le
  have B : (quad c)^[i] (((quad c)^[j-i] ∘ F) w) ∈ ball (critical n c) R := by
    rw [comp_apply,u.reaches,← iterate_add_apply,Nat.add_sub_of_le l.le,← critical_eq]
    exact mem_ball.mpr b
  obtain ⟨x,e,m,d⟩ := lens_value W h.chart origin origin (h.bridge u l.le).symm u.inside B
  rw [comp_apply,u.reaches] at m d
  rw [← iterate_add_apply,Nat.add_sub_of_le l.le,← critical_eq] at d
  exact ⟨x,e,by rw [m,critical_eq],d⟩

public lemma Hit.norm (h : Hit c n i R g v) (l : i ≤ j)
    (e : x ∈ Renorm.disk) (w : g x = critical (j-i) c) :
    ‖dyn c j‖ * ‖deriv g x‖ = R*‖dyn c (j-i)‖ := by
  have S := h.chart.slope e
  rw [w,mulAt] at S
  have Z := dyn_add c (j-i) i
  rw [Nat.add_sub_of_le l,(state c _ i).2.deriv] at Z
  rw [Z,norm_mul,mul_right_comm,S]

public lemma half (a : AnalyticOnNhd ℂ g Renorm.disk) (b : InjOn g Renorm.disk)
    (x₀ : ‖x‖ ≤ 1/2) : ‖deriv g x‖ ≤ 16*‖deriv g 0‖ ∧ dist (g x) (g 0) ≤ 2*‖deriv g 0‖ := by
  have t : ‖x‖ < 1 := by linarith only [x₀]
  have p := sub_pos.mpr t
  have d := Univalent.derivative_upper a b t
  have e := Univalent.growth a b t
  rw [le_div_iff₀ (pow_pos p _)] at d e
  rw [dist_eq_norm]
  have z : 1/2 ≤ 1-‖x‖ := by linarith only [x₀]
  constructor
  · linarith only [d,mul_le_mul_of_nonneg_left x₀ (norm_nonneg (deriv g 0)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) z 3) (norm_nonneg (deriv g x)),
      norm_nonneg (deriv g 0)]
  linarith only [e,mul_le_mul_of_nonneg_left x₀ (norm_nonneg (deriv g 0)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) z 2) (norm_nonneg (g x-g 0))]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
