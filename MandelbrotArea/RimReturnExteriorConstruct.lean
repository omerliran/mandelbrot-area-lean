module

public import MandelbrotArea.RimReturnExteriorBranches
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
# Uniform nice neighborhoods with a full exterior return buffer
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

variable {V A₀ D₀ W : Set ℂ}

public theorem collar (a : 1 ≤ K) (p : 0 < ε) (v : ε ≤ 1/10) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ R : ℝ, W ≤ R → ∃ L : ℝ, 6000 ≤ L ∧
      ∀ {c : ℂ} {n : ℕ}, 0 < n → Scale c n ‖critical n c‖ K →
        Contacts.Deep c n L → ∃ D V, Collar c (R*‖critical n c‖) ε D V := by
  let C := 100000/ε
  have h : 1024 ≤ C := (le_div_iff₀ p).mpr (by linarith only [v])
  obtain ⟨W,q,H⟩ := uniform a (κ:=C) (by linarith only [h])
  obtain ⟨X,_,J⟩ := extended a
  refine ⟨max W X,q.trans (le_max_left _ _),fun R m ↦ ?_⟩
  obtain ⟨u,t⟩ := max_le_iff.mp m
  obtain ⟨L,l,b⟩ := H R u
  obtain ⟨A,_,j⟩ := J (256*R) (by linarith only [u,q,t])
  refine ⟨max L A,l.trans (le_max_left _ _),?_⟩
  intro c n z s d
  have o := norm_pos_iff.mpr s.nz
  have r := zero_lt_one.trans_le (q.trans u)
  have g := (j z s (Powers.weaker d (le_max_right _ _))).2
  have w (x) (k : ℕ) := b (z:=x) (k:=k) z s (Powers.weaker d (le_max_left _ _))
  rw [mul_assoc] at g
  refine ⟨C*R*‖critical n c‖,_,mul_pos r o,p,v,?_,?_,g,fun a b ↦ w _ _ a b⟩
  · rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_right h (mul_pos r o).le
  have e : ε/100*C = 1000 := by unfold C; field_simp; norm_num
  rw [mul_assoc C,← mul_assoc (ε/100),e]
  linarith only [mul_pos r o]

/-- Any prescribed relative thickness is available. The extension and
buffer factors 1024 and 256 are independent of that thickness. -/
public theorem couple (a : 1 ≤ K) (p : 0 < ε) (v : ε ≤ 1/10) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ R : ℝ, W ≤ R → ∃ L : ℝ, 6000 ≤ L ∧
      ∀ {c : ℂ} {n : ℕ}, 0 < n → Scale c n ‖critical n c‖ K →
        Contacts.Deep c n L → ∃ U, Couple c (R*‖critical n c‖) ε U := by
  obtain ⟨W,b,j⟩ := collar a p v
  refine ⟨W,b,fun R m ↦ ?_⟩
  obtain ⟨L,l,h⟩ := j _ m
  refine ⟨L,l,?_⟩
  intro c n t s d
  obtain ⟨D,V,u⟩ := h t s d
  exact ⟨_,u.finished⟩

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
