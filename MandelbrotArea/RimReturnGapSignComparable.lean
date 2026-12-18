module

public import MandelbrotArea.RimReturnGapSignAnnulus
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
# Simultaneous comparison with every critical value at the original parameter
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

public lemma Mark.forward (m : Mark c y k L A) (h : Guided c n k L η) (p : i < k)
    (b : 1 ≤ A) :
    ‖critical i c‖ ≤ (1+8*A)*‖(quad c)^[i] y‖ := by
  have o := h.pos
  have Z := suffix_point m.root p.le
  have Q := h.floor (by omega : k-i ≤ k+1) (Nat.sub_pos_of_lt p) Z
  have U : 0 < ‖mulAt c ((quad c)^[i] y) (k-i)‖ := by
    have r : 0 < 8*‖mulAt c ((quad c)^[i] y) (k-i)‖ :=
      pos_of_mul_pos_left (o.trans_le Q) (norm_nonneg _)
    linarith only [r]
  have T := norm_sub_norm_le (critical i c) ((quad c)^[i] y)
  rw [← dist_eq_norm,dist_comm] at T
  apply le_of_mul_le_mul_left _ U
  linarith only [mul_le_mul_of_nonneg_left T U.le,m.along i p.le,
    mul_le_mul_of_nonneg_left Q (zero_le_one.trans b)]

public lemma close_value (h : Guided c n k L η) (w : i < k)
    (v : dist ((quad c)^[i] y) (critical i c) ≤ A*‖dyn c i‖*L^2)
    (b : 1 ≤ A) :
    ‖(quad c)^[i] y‖ ≤ (1+8*A)*‖critical i c‖ := by
  obtain ⟨_,g,X,U,V,_⟩ := h.chart
  have D := prefix_width X U (w.trans h.short)
  rw [critical_step] at D
  have p := h.pos.trans_le (h.earlier i w.le)
  have Q : ‖dyn c i‖*‖deriv g 0‖ ≤ 2*‖critical i c‖ := by
    apply le_of_mul_le_mul_left _ p
    linarith only [D]
  have P := (mul_le_mul_of_nonneg_left V (norm_nonneg (dyn c i))).trans Q
  have T := norm_sub_norm_le ((quad c)^[i] y) (critical i c)
  rw [← dist_eq_norm] at T
  linarith only [v,T,mul_le_mul_of_nonneg_left P (zero_le_one.trans b),
    mul_pos (one_pos.trans_le b) p]

public theorem joint (p : 0 < η) (q : η < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k n : ℕ} {L : ℝ},
      c ∉ attracting → Guided c n k L η →
      ∃ y, Mark c y k L A ∧ Tracks c y k (1+8*A) := by
  let A := 1+Rotor.reach η+Rotor.reach η*Rotor.barrier η
  have e : 0 < Rotor.reach η := by unfold Rotor.reach; positivity
  have D : 0 < Rotor.barrier η := by
    have := one_pos.trans_le (stretch_one p q)
    unfold Rotor.barrier
    positivity
  have C := mul_pos e D
  have b : 1 ≤ A := by unfold A;linarith only [e,C]
  have v : Rotor.reach η ≤ A := by unfold A;linarith only [C]
  refine ⟨A,b,?_⟩
  intro c k n L s h
  obtain ⟨y,z,F⟩ := Rotor.marking h (fun _ _ w ↦ s (mem_iUnion.mpr ⟨_,w⟩))
  have U (i) (w : i ≤ k) : dist ((quad c)^[i] y) (critical i c) ≤ A*‖dyn c i‖*L^2 :=
    (F _ w).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right v (norm_nonneg _)) (sq_nonneg _))
  have M : Mark c y k L A := by
    refine ⟨z,?_,?_⟩
    · simpa only [iterate_zero_apply,critical_eq,show dyn c 0 = 1 from rfl,norm_one,mul_one]
        using U 0 (Nat.zero_le _)
    intro i l
    have t := Rotor.mark_slope h l (F _ l).2.1 (F _ le_rfl).2.2
    have Z := mul_le_mul_of_nonneg_left (F _ l).1
      (norm_nonneg (mulAt c ((quad c)^[i] y) (k-i)))
    unfold A
    linarith only [Z,mul_le_mul_of_nonneg_left t (mul_pos e h.pos).le,
      mul_pos C h.pos,mul_pos e h.pos,h.pos]
  exact ⟨y,M,fun _ l ↦ ⟨M.forward h l b,close_value h l (U _ l.le) b⟩⟩

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
