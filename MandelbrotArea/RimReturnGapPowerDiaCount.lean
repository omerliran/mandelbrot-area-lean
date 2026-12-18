module

public import MandelbrotArea.RimReturnGapPowerDiaScale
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
# Separation of preimages of zero in an uncentered return chart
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

public structure Marked (c : ℂ) (g : ℂ → ℂ) (m i : ℕ) (δ : ℝ) : Prop where
  depth : m ≤ i
  point : ∃ z, ‖z‖ ≤ 1-δ ∧ g z = critical (i-m) c

public lemma excludes (h : Expansion.Pullback c x m R g)
    (v : w ∈ Renorm.disk) (p : x+(R:ℂ)*w = 0)
    (a : l ≤ i) (b : i < j) (d : j-l ≤ m) :
    sheet c g m l i w ∉ sheet c g m l j '' Renorm.disk := by
  rintro ⟨z,q,H⟩
  have A : Expansion.Pullback c x (j-i) R ((quad c)^[m-(j-i)] ∘ g) :=
    Backward.through h (by omega)
  apply Backward.omit_origin A (Nat.sub_pos_of_lt b)
  refine ⟨z,q,?_⟩
  have X := congrArg ((quad c)^[i-l]) H
  rw [sheet,sheet,comp_apply,comp_apply,← iterate_add_apply,← iterate_add_apply,
    show i-l+(m-(j-l))=m-(j-i) by omega,show i-l+(m-(i-l))=m by omega,
    h.solves _ v,p] at X
  exact X

public lemma anchor (s : InfiniteReturns c) (h : Expansion.Pullback c x m R g)
    (d : 0 < δ) (a : l ≤ i) (b : i-l ≤ m) (w : Marked c g m i δ)
    (u : ‖dyn c i‖ ≤ 64*‖dyn c l‖) (r : ‖dyn c l‖ ≤ 64*‖dyn c i‖) :
    ∃ z, ‖z‖ ≤ 1-δ ∧ sheet c g m l i z = critical l c ∧
      R ≤ 64*‖deriv (sheet c g m l i) z‖ ∧ ‖deriv (sheet c g m l i) z‖ ≤ 64*R := by
  have A : Expansion.Pullback c x (i-l) R (sheet c g m l i) := Backward.through h b
  have y := w.depth
  obtain ⟨z,q,H⟩ := w.point
  have E : sheet c g m l i z = critical l c := by
    unfold sheet
    rw [comp_apply,H,critical_eq,← iterate_add_apply,show m-(i-l)+(i-m)=l by omega,← critical_eq]
  have W := A.slope (mem_ball_zero_iff.mpr (show ‖z‖ < 1 by linarith only [q,d]))
  rw [E,mulAt] at W
  have D : ‖dyn c i‖*‖deriv (sheet c g m l i) z‖ = R*‖dyn c l‖ := by
    have H := dyn_add c l (i-l)
    rw [Nat.sub_add_cancel a,(state c _ _).2.deriv] at H
    rw [H,norm_mul,mul_right_comm,W]
  refine ⟨z,q,E,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short s l).nonzero)
    linarith only [D,mul_le_mul_of_nonneg_right u (norm_nonneg (deriv (sheet c g m l i) z))]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short s i).nonzero)
  linarith only [D,mul_le_mul_of_nonneg_left r A.pos.le]

public theorem count (d : 0 < δ) :
    ∃ N : ℕ, ∀ {c x : ℂ} {m l : ℕ} {R : ℝ} {g : ℂ → ℂ}
       {ι : Type} [Fintype ι] {t : ι → ℕ}, InfiniteReturns c →
       Expansion.Pullback c x m R g → ‖x‖ ≤ (1-δ)*R →
       Injective t →
       (∀ i, l ≤ t i ∧ t i-l ≤ m ∧ Marked c g m (t i) δ ∧
          ‖dyn c (t i)‖ ≤ 64*‖dyn c l‖ ∧ ‖dyn c l‖ ≤ 64*‖dyn c (t i)‖) →
       Fintype.card ι ≤ N := by
  obtain ⟨C,ε,a,b,W⟩ := disk d
  obtain ⟨N,F⟩ := coincident 0 (show 0 < ε/(2*C) by positivity)
  refine ⟨N,?_⟩
  intro c x m l R g ι _ t s h y Q U
  have p := h.pos
  let w := -x/(R:ℂ)
  have z : ‖w‖ ≤ 1-δ := by
    rw [show w = -x/(R:ℂ) by rfl,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg p.le,
      div_le_iff₀ p]
    exact y
  let G := fun i ↦ sheet c g m l (t i)
  have Y (i) : dist (G i w) (critical l c) ≤ C*R ∧
      ball (G i w) (ε*R) ⊆ G i '' Renorm.disk := by
    obtain ⟨u,H,k,e,r⟩ := U i
    obtain ⟨v,q,B,L,D⟩ := anchor s h d u H k e r
    have A : Expansion.Pullback c x (t i-l) R (G i) := Backward.through h H
    rw [← B]
    exact W A.ana A.inj p z q L D
  by_contra! e
  obtain ⟨i,j,o,K⟩ := F (X:=fun i _ ↦ G i w) e (mul_pos a p)
    (c:=critical l c) (fun i _ ↦ by linarith only [(Y i).1,mul_pos a p])
  have T : dist (G i w) (G j w) < ε*R := by
    have V := K 0
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at V
    apply lt_of_mul_lt_mul_left _ a.le
    linarith only [V,mul_pos b (mul_pos a p)]
  have X (i j) (B : t i < t j) (D : dist (G i w) (G j w) < ε*R) : False :=
    excludes h (mem_ball_zero_iff.mpr (show ‖w‖ < 1 by linarith only [z,d]))
      (by unfold w;rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_neg_cancel])
      (U i).1 B (U j).2.1 ((Y j).2 (mem_ball.mpr D))
  rcases lt_or_gt_of_ne (show t i ≠ t j from fun y ↦ o (Q y)) with r|r
  · exact X i j r T
  exact X j i r (by rw [dist_comm];exact T)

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
