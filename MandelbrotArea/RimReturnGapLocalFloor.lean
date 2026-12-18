module

public import MandelbrotArea.RimReturnGapLocalDistance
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
# A bounded target derivative floor from comparisons at nearby critical orbit points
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

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

variable {J : ℝ}

/-- The root distance is compared against the displacement of the
marked root. This extra factor is fixed before choosing the record. -/
@[expose] public def reachFactor (B K η ι : ℝ) :=
  let L := (1+8*K/η)*B^3
  L*(2+L*(4/ι))

public lemma Pinned.reach (h : Pinned c (n+1) A C)
    (b : 1 ≤ B) (k : 1 ≤ K) (o : 0 < ι) (e : 0 < η)
    (l : 0 < d) (j : 1 ≤ J) (u : ∀ y ∈ zeros c n, d ≤ J*dist y c)
    (s : J*reachFactor B K η ι ≤ C)
    (t : Control (deviation c n) z (η*d) (d*‖dyn c n‖) (B^3))
    (w : dist (critical m c) ((quad c)^[n] z) ≤ 8*K*d*‖deriv ((quad c)^[n]) z‖)
    (v : ι * (d*‖dyn c n‖) ≤ 4 * ‖critical n c‖) (a : m ≤ n) :
    ‖dyn c (n+1)‖ ≤ A * ‖dyn c (m+1)‖ := by
  have W := one_pos.trans_le j
  apply h (d/J) (by positivity) (fun _ i _ y ↦ (div_le_iff₀' W).mpr
    (u _ ⟨_,Nat.le_of_lt_succ i,y⟩)) _ (Nat.succ_le_succ a)
  let L := (1+8*K/η)*B^3
  have V : 0 ≤ L := by unfold L;positivity
  have D : dist (critical m c) (critical n c) ≤ L*(d*‖dyn c n‖) := by
    have r := t.1
    have q := t.2
    rw [Growth.deviation,← dist_eq_norm] at r
    rw [slope_eq] at q
    apply le_of_mul_le_mul_left _ e
    unfold L
    have U : η * (1+8*K/η) = η + 8*K := by field_simp
    rw [← mul_assoc,← mul_assoc,← mul_assoc,U]
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ 8*K by positivity),
      mul_le_mul_of_nonneg_left (dist_triangle (critical m c) ((quad c)^[n] z)
        (critical n c)) e.le,mul_le_mul_of_nonneg_left r e.le,mul_le_mul_of_nonneg_left w e.le]
  have Y : L * (2 + L * (4/ι)) ≤ 2 * (C/J) := by
    have R := (le_div_iff₀' W).mpr s
    change L * (2 + L * (4/ι)) ≤ C/J at R
    have p : 0 ≤ L * (2 + L * (4/ι)) := by positivity
    linarith only [p,R]
  exact (step_distance V l o D v Y).trans_eq (by ring)

public lemma direct_product (t : ‖dyn c (n+1)‖ ≤ A*‖dyn c (m+1)‖)
    (p : 1 ≤ A) (v : 0 < σ) (l : 0 < d)
    (w : σ * ‖dyn c m‖ ≤ 64*‖deriv ((quad c)^[n]) z‖)
    (y : dist (critical m c) ((quad c)^[n] z) ≤ 8*K*d*‖deriv ((quad c)^[n]) z‖) :
    σ * ‖critical n c‖ * (d * ‖dyn c n‖) ≤
      64*A*(d*‖deriv ((quad c)^[n]) z‖)*(‖(quad c)^[n] z‖+8*K*(d*‖deriv ((quad c)^[n]) z‖)) := by
  rw [Rescaling.critical_step c n,Rescaling.critical_step c m] at t
  rw [dist_eq_norm] at y
  have Y := (norm_sub_norm_le _ _).trans y
  linarith only [mul_le_mul_of_nonneg_left t (mul_pos v l).le,
    mul_le_mul_of_nonneg_right w (show 0 ≤ A*d*‖critical m c‖ by positivity),
    mul_le_mul_of_nonneg_left Y (show 0 ≤ A*d*‖deriv ((quad c)^[n]) z‖ by positivity)]

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
