module

public import MandelbrotArea.RimReturnGapPowerContactCross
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
# A family of inverse charts from one contact and an obstruction to nesting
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

namespace Contact
variable {N : ℕ} {l₁ : ℕ}

public structure Site (c : ℂ) (g : ℂ → ℂ) (m i : ℕ) : Prop where
  depth : m ≤ i
  point : ∃ z, ‖z‖ ≤ 1/2 ∧ g z = critical (i-m) c

@[expose] public def sheet (c : ℂ) (g : ℂ → ℂ) (m a i : ℕ) : ℂ → ℂ :=
  (quad c)^[m-(i-a)] ∘ g


public structure Protected (c : ℂ) (n m : ℕ) (R δ : ℝ) (g : ℂ → ℂ) : Prop where
  depth : m ≤ n
  chart : Expansion.Pullback c (critical n c) m R g
  base : g 0 = critical (n-m) c
  obstruction : (∃ v, Hit c n m R g v ∧ δ ≤ 1-‖v‖) ∨ ‖critical n c‖ ≤ (1-δ)*R

public lemma zero_excludes (h : Protected c n m R δ g) (y : ‖critical n c‖ ≤ (1-δ)*R)
    (t : 1-δ < η) (o : η ≤ 1) (a : l ≤ i) (b : i < j) (d : j-l ≤ m)
    (f : MapsTo (sheet c g m l i) (ball 0 η) ((sheet c g m l j) '' Renorm.disk)) : False := by
  have p := h.chart.pos
  let w := -(critical n c)/(R:ℂ)
  have e : w ∈ ball (0:ℂ) η := by
    rw [mem_ball_zero_iff]
    unfold w
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_iff₀ p]
    exact y.trans_lt (mul_lt_mul_of_pos_right t p)
  obtain ⟨z,q,H⟩ := f e
  have A : Expansion.Pullback c (critical n c) (j-i) R ((quad c)^[m-(j-i)] ∘ g) :=
    Backward.through h.chart (by omega)
  apply Backward.omit_origin A (Nat.sub_pos_of_lt b)
  refine ⟨z,q,?_⟩
  have X := congrArg ((quad c)^[i-l]) H
  rw [sheet,sheet,comp_apply,comp_apply,← iterate_add_apply,← iterate_add_apply,
    show i-l+(m-(j-l))=m-(j-i) by omega,show i-l+(m-(i-l))=m by omega,
    h.chart.solves _ (ball_subset_ball o e)] at X
  unfold w at X
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_neg_cancel] at X
  exact X

public lemma chart (h : Expansion.Pullback c (critical n c) m R g) (b : i-l ≤ m) :
    Expansion.Pullback c (critical n c) (i-l) R (sheet c g m l i) :=
  Backward.through h b

public lemma marked (s : InfiniteReturns c) (h : Expansion.Pullback c (critical n c) m R g)
    (a : l ≤ i) (b : i-l ≤ m) (w : Site c g m i)
    (u : ‖dyn c i‖ ≤ 64*‖dyn c l‖) (r : ‖dyn c l‖ ≤ 64*‖dyn c i‖) :
    Mark (sheet c g m l i) (critical l c) R := by
  have A := chart h b
  have y := w.depth
  obtain ⟨z,q,d⟩ := w.point
  have E : sheet c g m l i z = critical l c := by
    unfold sheet
    rw [comp_apply,d,critical_eq,← iterate_add_apply,show m-(i-l)+(i-m)=l by omega,← critical_eq]
  have W := A.slope (mem_ball_zero_iff.mpr (show ‖z‖ < 1 by linarith only [q]))
  rw [E,mulAt] at W
  have D : ‖dyn c i‖*‖deriv (sheet c g m l i) z‖ = R*‖dyn c l‖ := by
    have H := dyn_add c l (i-l)
    rw [Nat.sub_add_cancel a,(state c _ _).2.deriv] at H
    rw [H,norm_mul,mul_right_comm,W]
  refine ⟨A.ana,A.inj,z,q,E,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short s l).nonzero)
    linarith only [D,mul_le_mul_of_nonneg_right u (norm_nonneg (deriv (sheet c g m l i) z))]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short s i).nonzero)
  linarith only [D,mul_le_mul_of_nonneg_left r A.pos.le]

public theorem separated (h : Hit c n m R g v) (t : ‖v‖ < η)
    (p : 1/2 < η) (o : η ≤ 1)
    (a : l ≤ i) (b : i < j) (d : j-l ≤ m)
    (W : Site c g m i) (U : Site c g m j)
    (f : MapsTo (sheet c g m l j) (ball 0 η) ((sheet c g m l i) '' Renorm.disk)) : False := by
  have Q := U.depth
  have V := W.depth
  obtain ⟨z,u,e⟩ := U.point
  obtain ⟨w,r,y⟩ := W.point
  have H : MapsTo ((quad c)^[m-(j-i)] ∘ g) (ball 0 η) (ball (critical n c) R) := by
    intro t h₀
    obtain ⟨x,q,X⟩ := f h₀
    have A := (coord_at (chart h.chart (show i-l ≤ m by omega)) q).1
    rw [X,sheet,comp_apply,← iterate_add_apply,show i-l+(m-(j-l))=m-(j-i) by omega] at A
    exact A
  refine reject h (Nat.sub_pos_of_lt b) (by omega) (by linarith only [p]) o t H
    (mem_ball_zero_iff.mpr (u.trans_lt p))
    (mem_ball_zero_iff.mpr (r.trans_lt (p.trans_le o))) ?_ ?_
  · rw [e,y,critical_eq,critical_eq,← iterate_add_apply,← iterate_add_apply,
      show m-(j-i)+(j-m) = m+(i-m) by omega]
  rw [e,y,critical_eq,critical_eq,← iterate_add_apply,show j-i+(i-m)=j-m by omega]

end Contact

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
