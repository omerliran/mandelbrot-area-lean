module

public import MandelbrotArea.RimReturnGapCoupledMeet
public import MandelbrotArea.RescaleFreeGrowth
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
# Earlier agreement at a guided time forces a derivative loss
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

namespace Coupled
open Rescaling Rescaling.Span
variable {θ σ μ δ : ℝ}

/-- Every diagonal branch has arbitrarily large remaining derivative
at every earlier visit on a bounded scale if coverage fails. -/
public theorem fast (s : c ∉ attracting) (f : ¬Ample c)
    (p : 0 < δ) (u : 1 ≤ T) (v : 0 < K) :
    ∀ᶠ k in atTop, ∀ {j n : ℕ} {x : ℂ} {L η : ℝ},
      Guided c n k L η → Diagonal c x k δ → j < k → ‖critical j c‖ ≤ T*L →
        K < ‖mulAt c ((quad c)^[j] x) (k-j)‖ := by
  have B : 1 ≤ 4*T^2 := by linarith only [one_le_pow₀ u (n:=2)]
  obtain ⟨N,U⟩ := eventually_atTop.1 (free_unbounded s f p B v)
  filter_upwards [eventually_gt_atTop N] with k W
  intro j n x L η h d l q
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a,R,G,t,b,y,r,E,D⟩ := d.split l
    rw [show k+1-j=k-j+1 by omega] at r ⊢
    rw [← E]
    exact U k (by omega) t b y (by omega) (by omega) (bounded_point h q) r D

public theorem loss (s : c ∉ attracting) (f : ¬Ample c) (p : 0 < δ)
    (u : 1 ≤ T) (a : 0 < η) (b : η < 1) (v : 0 < ε) :
    ∀ᶠ k in atTop, ∀ {j n : ℕ} {x y : ℂ} {L : ℝ},
      Guided c n k L η → Diagonal c x k δ → Matched c y k L η →
      j < k → ‖critical j c‖ ≤ T*L → (quad c)^[j+1] x = (quad c)^[j+1] y →
      ‖dyn c (j+1)‖ < ε := by
  have t := one_pos.trans_le u
  filter_upwards [fast s f p u (div_pos (cost_pos t a b) v)] with k H
  intro j n x y L h d M l q e
  have D := (div_lt_iff₀ v).mp (H h d l q)
  by_contra! F
  exact D.not_ge (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right F
    (norm_nonneg _)).trans (together M h l q t e))

public theorem covered (s : c ∉ attracting) (p : 0 < δ)
    (u : 1 ≤ T) (a : 0 < η) (b : η < 1) (v : 0 < ε)
    (h : ∃ᶠ k in atTop, ∃ n L x y j, Guided c n k L η ∧ Diagonal c x k δ ∧
      Matched c y k L η ∧ j < k ∧ ‖critical j c‖ ≤ T*L ∧
      (quad c)^[j+1] x = (quad c)^[j+1] y ∧ ε ≤ ‖dyn c (j+1)‖) : Ample c := by
  by_contra f
  obtain ⟨k,⟨n,L,x,y,j,G,D,M,l,r,q,F⟩,H⟩ := (h.and_eventually (loss s f p u a b v)).exists
  exact (H G D M l r q).not_ge F

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
