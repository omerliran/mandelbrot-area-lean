module

public import MandelbrotArea.RimReturnExteriorGate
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
# Selecting the exterior scale before specifying the return depth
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

public structure Wide (K κ R T : ℝ) : Prop where
  one : 1 ≤ R
  margin : 32*K^3 ≤ T
  ample : 1024*(3*κ*R)+1 < T/4
  inside : 1+2*K < 3*κ*R
  collar : K*T ≤ (R/2)^2
  clears : 1000*(priceCap (40*K^2)+K) < (R/2)^2

public theorem choose (b : 1 ≤ κ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ R : ℝ, W ≤ R → Wide K κ R (16384*κ*R) := by
  obtain ⟨W,p,q,v,t,w⟩ : ∃ W : ℝ, 1 ≤ W ∧ 32*K^3 ≤ W ∧ 1+2*K ≤ W ∧
      65536*K*κ ≤ W ∧ 4000*(priceCap (40*K^2)+K)+1 ≤ W := by
    exact ⟨max 1 (max (32*K^3) (max (1+2*K)
      (max (65536*K*κ) (4000*(priceCap (40*K^2)+K)+1)))),by order,by order,by order,
      by order,by order⟩
  refine ⟨W,p,fun R h ↦ ?_⟩
  have i := p.trans h
  have j := mul_le_mul_of_nonneg_right b (zero_lt_one.trans_le i).le
  exact ⟨i,by linarith only [j,i,h,q],by linarith only [j,i],by linarith only [j,i,v,h],
    by linarith only [mul_le_mul_of_nonneg_right (t.trans h) (zero_lt_one.trans_le i).le],
    by nlinarith only [w,h,i]⟩

public theorem Wide.gate (h : Wide K κ R T) (s : Scale c n ‖critical n c‖ K)
    (l : 0 < n) (d : Contacts.Deep c n (1000*T)) :
    ∃ x y r, Gate c x y n K r T (3*κ*R*‖critical n c‖) ((R*‖critical n c‖/2)^2) := by
  obtain ⟨r,b⟩ := room s h.margin d
  obtain ⟨x,y,w⟩ := b.roots
  have k := s.one
  have u : 32 ≤ T := by linarith only [h.margin,one_le_pow₀ k (n:=3)]
  have p := norm_pos_iff.mpr s.nz
  have a := Lift.param_bound l (Powers.weaker d (by linarith only [u]))
  have v := d 0 l
  rw [show critical 0 c = c by rfl] at v
  have A := mul_lt_mul_of_pos_right h.ample p
  refine ⟨x,y,r,a,b,w,?_,?_,?_,?_,?_⟩
  · linarith only [A,v,a,p]
  · linarith only [A]
  · exact mul_lt_mul_of_pos_right h.inside p
  · exact b.small.trans ((mul_le_mul_of_nonneg_right h.collar (sq_nonneg _)).trans_eq
      (by ring))
  · exact (mul_lt_mul_of_pos_right h.clears (sq_pos_of_pos p)).trans_eq (by ring)

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
