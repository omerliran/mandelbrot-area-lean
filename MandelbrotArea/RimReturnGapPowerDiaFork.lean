module

public import MandelbrotArea.RimReturnGapPowerDiaShift
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# A common early inverse or a first opposite pair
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

@[expose] public def cut (c : ℂ) (g : ℂ → ℂ) (m j : ℕ) := (quad c)^[m-j] ∘ g

public lemma Window.before (h : Window c x i m R δ g) (l : m ≤ i) (k : j ≤ m) :
    Window c x i j R δ (cut c g m j) := by
  refine ⟨Backward.through h.chart k,h.zero,h.endpt,?_⟩
  rw [cut,comp_apply,h.base,critical_eq,← iterate_add_apply,show m-j+(i-m)=i-j by omega,
    ← critical_eq]

public lemma flipped (h : Expansion.Pullback c x k R g) (p : 0 < k) :
    Expansion.Pullback c x k R (-g) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  refine ⟨h.pos,h.ana.neg,?_⟩
  intro u v
  rw [iterate_succ_apply,Pi.neg_apply,quad,neg_sq]
  exact h.solves _ v

@[expose] public def Track (c : ℂ) (n i k : ℕ) (R δ C : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ k → Similar c n i j (critical (n-j) c) R δ C

@[expose] public def Fork (c x : ℂ) (n i m : ℕ) (R δ C : ℝ) (g : ℂ → ℂ) : Prop :=
  (Window c x n m R δ g ∧ Track c n i m R δ C) ∨
  ∃ k : ℕ, 0 < k ∧ k ≤ m ∧
    Window c x i k R δ (cut c g m k) ∧
    Window c x n k R δ (-(cut c g m k)) ∧
    Track c n i (k-1) R δ C ∧ Similar c n i k (-critical (n-k) c) R δ C

public theorem fork (d : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x : ℂ} {n i m : ℕ} {R : ℝ} {g : ℂ → ℂ},
      Window c x i m R δ g → m ≤ i → m ≤ n →
      dist (critical n c) x ≤ (1-δ)*R → Fork c x n i m R δ C g := by
  classical
  obtain ⟨C,p,W⟩ := shift d
  refine ⟨C,p,?_⟩
  intro c x n i m R g h l t b
  let v := coord x R (critical n c)
  let Z := fun j ↦ cut c g m j v
  have e : Z 0 = critical (n-0) c := by
    have a := coord_inside h.chart.pos _ (mem_ball.mpr
      (show dist (critical n c) x < R by linarith only [b,mul_pos d h.chart.pos]))
    unfold Z cut v
    rw [comp_apply,Nat.sub_zero,Nat.sub_zero,h.chart.solves _ a,coord,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.chart.pos.ne'),add_sub_cancel]
  have V {k} (o : k ≤ m) (B : ∀ j ≤ k, Z j = critical (n-j) c) :
      Track c n i k R δ C := by
    intro j u f
    have y := f.trans o
    have H := W (h.before l y) u (y.trans l) (y.trans t) b (congrArg (quad c) (B _ f))
    change Similar c n i j (Z j) R δ C at H
    rwa [B _ f] at H
  by_cases a : ∃ j, j ≤ m ∧ Z j ≠ critical (n-j) c
  · right
    let k := Nat.find a
    have y : k ≤ m ∧ Z k ≠ critical (n-k) c := Nat.find_spec a
    have u : 0 < k := Nat.pos_of_ne_zero (fun r ↦ y.2 (by rw [r,e]))
    have B (j) (o : j ≤ k-1) : Z j = critical (n-j) c := by
      by_contra D
      exact Nat.find_min a (show j < k by omega) ⟨by omega,D⟩
    have Q : quad c (Z k) = quad c (critical (n-k) c) := by
      calc
        _ = Z (k-1) := by
          unfold Z cut
          rw [comp_apply,comp_apply,show m-(k-1)=m-k+1 by omega,iterate_succ_apply']
        _ = _ := by
          rw [B _ le_rfl,critical_eq,critical_eq,show n-(k-1)=n-k+1 by omega,iterate_succ_apply']
    have X := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (show (Z k)^2 = (critical (n-k) c)^2 from add_right_cancel Q)).resolve_left y.2
    have H := h.before l y.1
    refine ⟨k,u,y.1,H,⟨flipped H.chart u,h.zero,b,?_⟩,V (by omega) B,?_⟩
    · exact neg_eq_iff_eq_neg.mpr X
    have A := W H u (by omega) (by omega) b Q
    change Similar c n i k (Z k) R δ C at A
    rwa [X] at A
  push Not at a
  left
  refine ⟨⟨h.chart,h.zero,b,?_⟩,V le_rfl a⟩
  have H := a m le_rfl
  unfold Z cut at H
  rwa [comp_apply,Nat.sub_self,iterate_zero_apply] at H

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
