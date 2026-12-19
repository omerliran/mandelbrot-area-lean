module

public import MandelbrotArea.RimReturnExteriorChoose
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
# Uniformly extended landing inverses outside the central return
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

public theorem Wide.inverse (h : Wide K κ R T) (b : 1 ≤ κ)
    (l : 0 < n) (s : Scale c n ‖critical n c‖ K) (d : Contacts.Deep c n (1000*T))
    (a : Periods.Backward.Clear c z k (R*‖critical n c‖/2))
    (q : ‖(quad c)^[k] z‖ ≤ 2*(R*‖critical n c‖)) :
    ∃ ψ, CentralInverse c k (κ*R*‖critical n c‖) ψ ∧ ψ ((quad c)^[k] z) = z := by
  obtain ⟨x,y,r,g⟩ := h.gate s l d
  have w (j : ℕ) (v : 0 < j) (u : j ≤ k) :
      (R*‖critical n c‖/2)^2 ≤ dist ((quad c)^[j] z) c := by
    rw [← Nat.sub_add_cancel v,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    have i := zero_lt_one.trans_le h.one
    exact pow_le_pow_left₀ (by positivity) (a _ (by omega)) 2
  have i := zero_lt_one.trans_le h.one
  have j := zero_lt_one.trans_le b
  have t := norm_pos_iff.mpr s.nz
  have u : (quad c)^[k] z ∈ ball (0:ℂ) (3*κ*R*‖critical n c‖) := by
    rw [mem_ball_zero_iff]
    linarith only [q,mul_le_mul_of_nonneg_right b (mul_pos i t).le,mul_pos i t]
  obtain ⟨ψ,H,m⟩ := Exterior.inverse g.roots.pins (by positivity) g.ready w u
  have e : ball (0:ℂ) (κ*R*‖critical n c‖) ⊆ ball 0 (128*(3*κ*R*‖critical n c‖)) :=
    ball_subset_ball (by linarith only [mul_pos (mul_pos j i) t])
  exact ⟨ψ,⟨by positivity,H.ana.mono e,fun _ z ↦ H.inv _ (e z)⟩,m⟩

/-- No assumption on the orbit beyond the deep return is used. -/
public theorem uniform (a : 1 ≤ K) (b : 1 ≤ κ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ R : ℝ, W ≤ R → ∃ L : ℝ, 6000 ≤ L ∧
      ∀ {c z : ℂ} {n k : ℕ}, 0 < n → Scale c n ‖critical n c‖ K →
        Contacts.Deep c n L → Periods.Backward.Clear c z k (R*‖critical n c‖/2) →
        ‖(quad c)^[k] z‖ ≤ 2*(R*‖critical n c‖) →
        ∃ ψ, CentralInverse c k (κ*R*‖critical n c‖) ψ ∧ ψ ((quad c)^[k] z) = z := by
  obtain ⟨W,w,t⟩ := Exterior.choose (K:=K) b
  refine ⟨W,w,fun R r ↦ ⟨1000*(16384*κ*R),?_,?_⟩⟩
  · linarith only [(t R r).margin,one_le_pow₀ a (n:=3)]
  exact fun l s d h q ↦ (t R r).inverse b l s d h q

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
