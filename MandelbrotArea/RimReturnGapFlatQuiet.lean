module

public import MandelbrotArea.RimReturnGapFlatExclude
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
# A fixed parameter gain at arbitrarily late guided times implies coverage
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
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem interior (s : InfiniteReturns c) (f : ¬Ample c)
    (p : 0 < η) (q : η < 1) (t : 0 < δ) :
    ∀ᶠ k in atTop, ∀ {n : ℕ} {L R : ℝ} {a : ℂ}, Guided c n k L η →
      clear c R k → 0 < R → (1+δ)*dist a c ≤ R → critical k a ≠ 0 := by
  obtain ⟨A,b,J⟩ := SignCross.joint p q
  let U := 1+8*A
  let B := 6+12/δ
  have u : 1 ≤ U := by unfold U;linarith only [b]
  have d : 1 ≤ B := by unfold B;linarith only [show 0 < 12/δ by positivity]
  filter_upwards [SignCross.diagonal s f b (show 0 < δ/(2+δ) by positivity),
    exclude s f b d u η] with k y H
  intro n L R a h v o m
  obtain ⟨r,D,l,w,g,Z,G,W⟩ := Coupled.margin t o m
  obtain ⟨z,F,T⟩ := J s.exceptional_mem.2 h
  obtain ⟨Y,M,rfl⟩ := Punctures.extend v (mem_ball_self o) le_rfl F.root
  have V : ball c (r+6*D) ⊆ ball c R := ball_subset_ball G
  have E : Coupled.Apart c (r+6*D) 0 Y := by
    intro x j
    rw [critical_eq,iterate_zero_apply,iterate_zero_apply]
    exact (y h F v M o ((mul_le_mul_of_nonneg_left (mem_ball.mp j).le
      (by positivity : 0 ≤ 1+δ/(2+δ))).trans W)).symm
  have S : Scene c n k L η A (r+6*D) Y :=
    ⟨b,h,F,fun _ j ↦ v _ (V j),⟨M.ana.mono V,fun _ j ↦ M.ends _ (V j)⟩,E⟩
  exact H S T l (by unfold B;linarith only [Z]) (by linarith only [mem_closedBall.mp g,l])

public theorem quiet (s : InfiniteReturns c) (f : ¬Ample c)
    (p : 0 < η) (q : η < 1) (t : 0 < δ) :
    ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η → Contacts.gain c k < δ := by
  filter_upwards [interior s f p q t] with k W
  intro n L h
  by_contra! u
  have o := s.exceptional_mem.2
  obtain ⟨m,g⟩ := gap_at_gain o (t.trans_le u)
  have v := g.2
  have e := (central_hit (Contacts.closest c k)).hit
  rw [m,Nat.add_sub_cancel] at v e
  have P := proximity_pos o k
  unfold Contacts.proximity at P
  apply W h v (by have := t.trans_le u;positivity) _ e
  rw [dist_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [u]) P.le

public theorem coverage (s : InfiniteReturns c) (p : 0 < η) (q : η < 1) (t : 0 < δ)
    (h : ∃ᶠ k in atTop, ∃ n L, Guided c n k L η ∧ δ ≤ Contacts.gain c k) : Ample c := by
  by_contra f
  obtain ⟨k,⟨n,L,W,d⟩,v⟩ := (h.and_eventually (quiet s f p q t)).exists
  exact (v W).not_ge d

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
