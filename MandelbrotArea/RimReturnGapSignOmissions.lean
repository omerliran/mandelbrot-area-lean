module

public import MandelbrotArea.RimReturnGapSignMove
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
# Phase and parameter omissions at the separating sign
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

public theorem omissions (h : Guided c n k L η) (m : Mark c (Y c) k L A)
    (b : 1 ≤ A) (d : Apart c R i Y) (v : clear c R k) (g : Pull c R k Y)
    (H : Core c R r D B) (p : a ∈ closedBall c r) (l : i < k)
    (u : z ∈ ball a (dist (Y a) a / Punctures.cost B (4*A))) :
    (quad a)^[i] z ≠ 0 ∧ (quad a)^[i] z ≠ (quad a)^[i] (Y a) := by
  have V (j : ℕ) (w : j ≤ k) (Z : ℂ → ℂ) (s : Pull c R j Z)
      (f : ∀ t ∈ ball c R, Z t ≠ t) : Z a ≠ z := by
    intro e
    have M := compare h m b d v g H p w s f
    rw [e] at M
    exact ((lt_div_iff₀' (one_pos.trans_le (cost_one (by linarith only [b]) _))).mp
      (mem_ball.mp u)).not_ge M
  constructor
  · intro E
    obtain ⟨Z,s,t⟩ := Punctures.extend v (H.inside p) l.le E
    exact V i l.le Z s (s.ne v l) t
  intro E
  obtain ⟨Z,s,t⟩ := Punctures.extend v (H.inside p) le_rfl
    ((Coupled.after E l.le).trans (g.ends _ (H.inside p)))
  apply V k le_rfl Z s _ t
  intro x y a₁
  apply d _ y
  have G := Pull.unique (Coupled.shift s l.le) (Coupled.shift g l.le) v (Nat.sub_le _ _) (H.inside p)
    (by rw [t];exact E) y
  simpa only [a₁,critical_eq] using G

@[expose] public def angle := 2*(Punctures.cost 2 1+1)

public lemma angle_pos : 0 < angle := by
  unfold angle
  linarith only [cost_one le_rfl 2]

public lemma opposite (q : 0 < D)
    (u : AnalyticOnNhd ℂ f (ball a D)) (v : AnalyticOnNhd ℂ g (ball a D))
    (x : ∀ t ∈ ball a D, f t ≠ 0) (y : ∀ t ∈ ball a D, g t ≠ 0)
    (w : ∀ t ∈ ball a D, f t ≠ g t) (e : f a = -g a) :
    ‖deriv f a - deriv (-g) a‖ * D ≤ angle * ‖f a‖ := by
  have H : Core a D (D/2) (D/2) 2 := ⟨half_pos q,by linarith,by linarith⟩
  have o := mem_closedBall_self (x:=a) (half_pos q).le
  have V : ball a (D/2) ⊆ ball a D := ball_subset_ball (by linarith)
  have W (t) (l : t ∈ ball a (D/2)) : ‖f t‖ ≤ Punctures.cost 2 1*‖(-g) t‖ := by
    rw [Pi.neg_apply,norm_neg]
    exact (carry H o (ball_subset_closedBall l) le_rfl u v x y w).upper
      (by rw [e,norm_neg,one_mul])
  have E := crossing_deriv (half_pos q) (u.mono V) (v.neg.mono V)
    (fun _ l ↦ neg_ne_zero.mpr (y _ (V l))) W e
  unfold angle
  linarith only [E]

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
