module

public import MandelbrotArea.RimReturnGapChronologyPrefix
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
# A decreasing family of punctured disks through the critical value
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

@[expose] public def punctures (c : ℂ) (R ρ : ℝ) (m : ℕ) :=
  {z : ℂ | dist z c < 2+R+ρ+2*‖c‖ ∧ ∀ j < m, (quad c)^[j] z ≠ 0}

public lemma target_floor {z : ℂ} (e : 2 + ‖c‖ ≤ ‖z‖) (k : ℕ) :
    ‖z‖ ≤ ‖(quad c)^[k] z‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    let x := (quad c)^[k] z
    have H : ‖x‖^2 ≤ ‖quad c x‖ + ‖c‖ := by
      simpa only [quad,add_sub_cancel_right,norm_pow] using norm_sub_le (quad c x) c
    have L : 2 ≤ ‖x‖ := by unfold x; linarith only [e,ih,norm_nonneg c]
    change ‖z‖ ≤ ‖quad c x‖
    change ‖z‖ ≤ ‖x‖ at ih
    linarith only [H,mul_le_mul_of_nonneg_right L (norm_nonneg x),ih,e]

public lemma Strip.maps_into (t : Strip c n i R g) (p : 0 < R) (u : 0 < ρ) :
    MapsTo g Renorm.disk (punctures c R ρ (n-i)) := by
  intro z e
  refine ⟨?_,fun _ l ↦ t.avoids e l⟩
  have E := dist_le_norm_add_norm (g z) c
  rcases lt_or_ge ‖g z‖ (2+‖c‖) with L|L
  · linarith only [L,E,p,u]
  linarith only [E,target_floor L (n-i),t.maps _ e,u,norm_nonneg c]

public lemma puncture_ball (h : Shielded c n B) (b : 1 ≤ B) (p : 0 < R)
    (l : m ≤ n+1) :
    ball c (‖critical n c‖^2/B) ⊆ punctures c R (‖critical n c‖^2/B) m := by
  intro z e
  refine ⟨by linarith only [mem_ball.mp e,p,norm_nonneg c],?_⟩
  intro j a x
  apply (mem_ball.mp e).not_ge
  rw [div_le_iff₀ (one_pos.trans_le b),mul_comm]
  exact h j (by omega) z x

public lemma next_subset (c : ℂ) (R ρ : ℝ) (m : ℕ) :
    punctures c R ρ (m+1) ⊆ punctures c R ρ m :=
  fun _ e ↦ ⟨e.1,fun j l ↦ e.2 j (Nat.lt_succ_of_lt l)⟩

public lemma restrict (t : Projection c S g) {V : Set ℂ} (h : V ⊆ S) :
    Projection c V g :=
  ⟨t.ana,t.at_zero,fun f a e m ↦ t.lifts f a e (m.mono_right h)⟩

end Chronology
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
