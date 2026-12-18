module

public import MandelbrotArea.RimReturnGapSignMark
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
# Moving a scale attached to an inverse avoiding the parameter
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

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma diagonal_free (d : Apart c R i Y) (v : a ∈ ball c R) : Y a ≠ a := by
  intro e
  apply d a v
  rw [critical_eq,e]

public theorem compare (h : Guided c n k L η) (m : Mark c (Y c) k L A)
    (b : 1 ≤ A) (d : Apart c R i Y) (v : clear c R k) (g : Pull c R k Y)
    (H : Core c R r D B) (p : a ∈ closedBall c r)
    (j₀ : j ≤ k) (w : Pull c R j Z) (f : ∀ t ∈ ball c R, Z t ≠ t) :
    dist (Y a) a ≤ Punctures.cost B (4*A) * dist (Z a) a := by
  have t : 1 ≤ 4*A := by linarith only [b]
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp p))
  by_cases e : Y c = Z c
  · rw [(agreement v (H.inside o) le_rfl j₀ g w e).2 (H.inside p)]
    exact le_mul_of_one_le_left dist_nonneg (cost_one t B)
  have J (x) (u : x ∈ ball c R) : Y x - x ≠ Z x - x := by
    intro E
    exact e ((agreement v u le_rfl j₀ g w (sub_left_inj.mp E)).2 (H.inside o))
  have U := m.distance h b j₀ (w.ends _ (H.inside o))
  rw [dist_eq_norm,dist_eq_norm] at U ⊢
  exact (carry (f:=fun x ↦ Y x-x) (g:=fun x ↦ Z x-x) H o p t
    (g.ana.fun_sub analyticOnNhd_id) (w.ana.fun_sub analyticOnNhd_id)
    (fun _ u ↦ sub_ne_zero.mpr (diagonal_free d u))
    (fun _ u ↦ sub_ne_zero.mpr (f _ u)) J).upper U

public theorem floor (h : Guided c n (k+1) L η) (m : Mark c (Y c) (k+1) L A)
    (b : 1 ≤ A) (d : Apart c R i Y) (v : clear c R (k+1)) (g : Pull c R (k+1) Y)
    (s : c ∉ attracting) (q : 0 < D) (u : r+D ≤ R) (t : 1 ≤ B) (e : r ≤ B*D)
    (p : a ∈ ball c r) (l : j ≤ k) :
    dist (Y a) a ≤ Punctures.cost (2*B) (4*A) * thickness B * ‖critical j a‖^2 := by
  have H : Core c R r D (2*B) := ⟨q,by linarith only [u],by linarith only [e]⟩
  obtain ⟨Z,G⟩ := nearest (by linarith only [q,u,dist_nonneg (x:=a) (y:=c),mem_ball.mp p]) v
  obtain ⟨l₀,w,X⟩ := G.root
  have V := compare h m b d v g H (ball_subset_closedBall p) (Nat.lt_succ_of_le w).le X
    (X.ne v (Nat.lt_succ_of_le w))
  rw [mul_assoc]
  exact V.trans (mul_le_mul_of_nonneg_left (G.uniform s q u t e p l)
    (zero_le_one.trans (cost_one (by linarith only [b]) _)))

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
