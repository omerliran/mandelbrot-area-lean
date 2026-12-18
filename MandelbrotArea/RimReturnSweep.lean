module

public import MandelbrotArea.RimReturnPayment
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
# Total loss across a band of stopping radii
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

/-- Use the stopping branch at the cutoff radius to reach a new index. -/
public lemma Stop.next (u : Stop c S n i d g) (w : Stop c S n j e f)
    (a : Contraction.First c R τ n S) (p : R ≤ d) (q : R ≤ e) (l : i < j) :
    e ≤ ‖critical i c‖ ∧ ‖critical i c‖ < d ∧
      ∃ k F, Stop c S n k ‖critical i c‖ F ∧ i < k ∧ k ≤ j := by
  have v := u.time w a p q l
  have o := q.trans v
  obtain ⟨k,F,h⟩ := stop a o
  refine ⟨v,u.position a p,k,F,h,?_,?_⟩
  · exact lt_of_not_ge fun z ↦ lt_irrefl _ ((u.order h a p o).mp z)
  exact (w.order h a q o).mpr ((w.position a q).trans_le v)

/-- The relevant indices are only those of stopping disks in the band. -/
@[expose] public def Rising (c : ℂ) (S : Set ℂ) (n : ℕ) (e d : ℝ) :=
  ∀ {k j F G b E}, Stop c S n k b F → Stop c S n j E G →
    e ≤ E → E ≤ b → b ≤ d → k < j → 2 * ‖dyn c k‖ ≤ ‖dyn c j‖

public lemma Rising.restrict (b : Rising c S n e d) (p : h ≤ d) :
    Rising c S n e h :=
  fun _ _ l t z ↦ b (by assumption) (by assumption) l t (z.trans p)

/-- Sweep a band of radii. Its width can be bounded using either
the first or the last derivative in the band. -/
public theorem sweep {i : ℕ} {g : ℂ → ℂ} {d : ℝ}
    (s : InfiniteReturns c) (a : Contraction.First c R τ n S) (t : τ ≤ 1/8)
    (y : 0 ≤ r) (z : r < 1) (l : d ≤ L*R) (m : R ≤ e*r)
    (q : R ≤ e) (k : e ≤ d) (v : Rising c S n e d)
    (u : Stop c S n i d g) (w : Stop c S n j e f) :
    d-e ≤ 4*(L*R)^2 * (2*‖dyn c j‖ - ‖dyn c i‖) ∧
      (d-e) * ‖dyn c i‖ ≤ 2 * (10*L^2/((1-r)^2*τ)) := by
  have p := q.trans k
  have A : d - ‖critical i c‖ ≤ 4*(L*R)^2*‖dyn c i‖ :=
    (u.forward s a p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (a.pos.trans_le p).le l 2) (by norm_num))
        (norm_nonneg _))
  have B := u.backward a t p l (m.trans (mul_le_mul_of_nonneg_right k y)) y z
  have h := (w.order u a q p).mpr ((w.position a q).trans_le k)
  rcases h.eq_or_lt with rfl|h
  · have g₀ := w.position a q
    have T := a.rate
    exact ⟨by linarith only [A,g₀],by
      linarith only [B,mul_le_mul_of_nonneg_right g₀.le (norm_nonneg (dyn c i)),
        show 0 ≤ 10*L^2/((1-r)^2*τ) by positivity]⟩
  obtain ⟨x,d₀,k₀,H,U,f₀,g₀⟩ := u.next w a p q h
  have j₀ := v u U x d₀.le le_rfl f₀
  have r₀ := sweep s a t y z (d₀.le.trans l) m q x (v.restrict d₀.le) U w
  constructor
  · linarith only [A,r₀.1,mul_le_mul_of_nonneg_left j₀ (sq_nonneg (L*R))]
  linarith only [B,r₀.2,mul_le_mul_of_nonneg_left j₀ (sub_nonneg.mpr x)]
termination_by j-i
decreasing_by omega

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
