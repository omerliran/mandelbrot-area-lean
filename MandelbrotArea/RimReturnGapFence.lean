module

public import MandelbrotArea.RimReturnGapControl
public import MandelbrotArea.RescaleHalfMany
public import MandelbrotArea.RescaleMiddle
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
# Critical visits separated by the length of the rescaled transition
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

open Rescaling

/-- A scale comparison at all earlier precritical roots. -/
@[expose] public def Shielded (c : ℂ) (k : ℕ) (B : ℝ) :=
  ∀ i ≤ k, ∀ x, (quad c)^[i] x = 0 → ‖critical k c‖^2 ≤ B * dist x c

public theorem Guided.shielded (h : Guided c n k L η) :
    Shielded c k (4*stretch (1-η)^2) := by
  intro i p x e
  have U := pow_le_pow_left₀ (norm_nonneg _) h.size 2
  rw [mul_pow] at U
  linarith only [U,mul_le_mul_of_nonneg_left (h.safe (p.trans_lt h.short) e)
    (sq_nonneg (stretch (1-η)))]

public lemma fence (h : Shielded c n B) (Q : TwoMinima c n K i j l)
    (t : T^2 * B ≤ 10^126*K^2) :
    T*‖critical n c‖ < ‖critical i c‖ := by
  obtain ⟨y,e,b⟩ := Q.step.scale.zero
  have J := Q.prior.trans (Q.step.lt.trans Q.step.stop)
  rw [Rescaling.sqsize,← critical_eq] at b
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [mul_pow]
  linarith only [b,mul_le_mul_of_nonneg_left (h _ J.le _ e) (sq_nonneg T),
    mul_le_mul_of_nonneg_right t (dist_nonneg (x:=y) (y:=c))]

/-- Every two earlier visits smaller than the first minimum have a
time separation longer than the intervening univalent branch. -/
public theorem separated (s : c ∉ attracting) (a : 1 ≤ K)
    (Q : TwoMinima c n K i j l)
    (u : ‖critical p c‖ < ‖critical i c‖)
    (v : ‖critical q c‖ < ‖critical i c‖) (b : p < q) :
    p + (Rescaling.gap i j + 1) ≤ q := by
  have X := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have Z := one_pos.trans_le a
  have r : 0 < K*‖critical i c‖ := mul_pos Z X
  have H := Q.step.cleared (K:=K) le_rfl
  have A := le_mul_of_one_le_left X.le a
  have J : dist (critical (p+1) c) c ≤ (K*‖critical i c‖)^2 := by
    rw [square_distance]
    exact pow_le_pow_left₀ (norm_nonneg _) (u.le.trans A) _
  by_contra! d
  have Y : K*‖critical i c‖ ≤ ‖(quad c)^[q-(p+1)] (critical (p+1) c)‖ := by
    apply disk_clear s r _ J (show q-(p+1) < Rescaling.gap i j by omega)
    intro y t
    rw [mul_pow,← mul_assoc,critical_eq]
    exact H y t
  rw [critical_eq (p+1),← iterate_add_apply,Nat.sub_add_cancel b,← critical_eq] at Y
  exact v.not_ge (A.trans Y)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
