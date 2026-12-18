module

public import MandelbrotArea.RimReturnGapGuided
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
# Uniform critical returns with clearance for both critical values and earlier preimages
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

public lemma stretch_one (p : 0 < η) (a : η < 1) :
    1 ≤ stretch (1-η) := by
  have J := stretch_mono le_rfl (sub_nonneg.mpr a.le)
    (show 1-η<1 by linarith only [p])
  rwa [stretch_zero] at J

namespace Guided

public lemma size (h : Guided c n k L η) :
    ‖critical k c‖ ≤ stretch (1-η)*L := by
  obtain ⟨_,_,Y,z,_,_,_,M,F,T⟩ := h.chart
  have J := before Y M h.short
  rw [z,← critical_eq,F] at J
  exact J.trans (mul_le_mul_of_nonneg_left (T.trans
    (div_le_self h.pos.le (by norm_num))) (sq_nonneg _))

public lemma upper (h : Guided c n k L η) :
    ‖dyn c (k+1)‖ ≤ 4*stretch (1-η)^2 := by
  obtain ⟨_,_,Y,z,L₀,_⟩ := h.chart
  exact width_lower Y z h.short L₀ h.pos h.size

public lemma safe (h : Guided c n k L η)
    (i : j < n) (m : (quad c)^[j] y = 0) :
    L^2 ≤ 4*dist y c := by
  obtain ⟨_,_,Y,z,L₀,_⟩ := h.chart
  exact L₀.trans (root_distance Y z i m)

public lemma earlier_width (h : Guided c n k L η) (i : j < n) :
    ‖dyn c (j+1)‖ * L^2 ≤ 4 * ‖critical j c‖^2 := by
  obtain ⟨_,_,Y,z,L₀,_⟩ := h.chart
  exact (mul_le_mul_of_nonneg_left L₀ (norm_nonneg _)).trans (prefix_width Y z i)

public lemma small_size (h : Guided c n k L η) (p : 0 < r)
    (u : ∀ {R : ℝ}, Backward.Inverse c (critical n c) c n R → R < r^2 * ‖dyn c n‖) :
    L < r := by
  obtain ⟨_,_,Y,z,L₀,_⟩ := h.chart
  apply lt_of_pow_lt_pow_left₀ 2 p.le
  apply lt_of_mul_lt_mul_left _ (norm_nonneg (dyn c n))
  rw [mul_comm _ (r^2)]
  exact ((mul_le_mul_of_nonneg_left L₀ (norm_nonneg _)).trans_eq (chart_size Y z)).trans_lt
    (u ⟨_,Y,z⟩)

end Guided

/-- Absolute constants. The derivative at each selected return is
bounded above and bounded away from zero. -/
public theorem guided_samples :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ η < 1 ∧
      ∀ c : ℂ, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
        ∃ᶠ k : ℕ in atTop, ‖critical k c‖ < δ ∧
          ∃ n L, Low c A n ∧ Guided c n k L η := by
  obtain ⟨A,p,H⟩ := Visits.frequent_low
  obtain ⟨η,t,r,a,b⟩ := fraction p
  refine ⟨A,η,p,t,r,?_⟩
  intro c s δ u
  rw [frequently_atTop]
  intro j
  obtain ⟨i,_,e⟩ := (Finset.range (j+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  let R := min δ ‖critical i c‖ / stretch (1-η)
  have v := one_pos.trans_le (stretch_one t r)
  have hR : 0 < R := div_pos (lt_min u (norm_pos_iff.mpr (s.no_center i))) v
  obtain ⟨n,h,y,d⟩ := ((H c s).and_eventually
    ((eventually_gt_atTop 0).and (diminishing s (sq_pos_of_pos hR)))).exists
  obtain ⟨k,L,G⟩ := guided_record (no_short s n) h y p t r a b
  have D := (lt_div_iff₀ v).mp (G.small_size hR d)
  rw [mul_comm] at D
  obtain ⟨E,F⟩ := lt_min_iff.mp (G.size.trans_lt D)
  exact ⟨k,le_of_not_gt (fun l ↦ F.not_ge (e k (Finset.mem_range.mpr (by omega)))),
    E,n,L,h,G⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
