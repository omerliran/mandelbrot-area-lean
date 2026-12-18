module

public import MandelbrotArea.RescaleBranchContinue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A large gap in the marked backward orbit persists on each inner disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Branch
open Powers
variable {C L : ℝ}

public lemma reciprocal (h : Pull c R (n+1) f) (l : i < n) :
    FewHits (fun x ↦ f x / Rigidity.point f (i+1) x) c R 0 ∧
      ∀ x ∈ ball c R, f x / Rigidity.point f (i+1) x ≠ 0 := by
  have a := Nat.succ_lt_succ l
  have v (x) (t : x ∈ ball c R) : Rigidity.point f (i+1) x ≠ 0 := h.simple_root a t
  have e (x) (t : x ∈ ball c R) : f x / Rigidity.point f (i+1) x ≠ 0 :=
    div_ne_zero (h.simple_root (Nat.succ_pos _) t) (v _ t)
  refine ⟨⟨fun _ t ↦ (h.ana _ t).div ((Rigidity.marks h a.le).ana _ t)
    (v _ t),∅,le_rfl,?_⟩,e⟩
  rintro x t (w|w)
  · exact (e x t w).elim
  exact (h.apart (Nat.succ_pos _) a.le t ((div_eq_one_iff_eq (v _ t)).mp w)).elim

public theorem spacing (L : ℝ) (b : 1 ≤ B) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {c : ℂ} {n : ℕ} {R D r : ℝ} {f}, Pull c R (n+1) f → 0 < D →
      r+5*D ≤ R → r ≤ L*D → Spaced c (f c) n K →
      ∀ x ∈ closedBall c r, Spaced x (f x) n B := by
  obtain ⟨K,k,u⟩ := FewHits.across 0 L b
  refine ⟨K+1,by linarith only [k],?_⟩
  intro c n R D r f h a m t e x q i v
  obtain ⟨w,g⟩ := reciprocal h v
  have p : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp q)
  have o : r < R := by linarith only [a,m]
  have d : f c ≠ 0 := h.simple_root (Nat.succ_pos n) (mem_ball_self (p.trans_lt o))
  by_contra! l
  have s := u w g a m (by rwa [mul_comm]) q (mem_closedBall_self p)
    ((Ramified.as_ratio (h.simple_root (Nat.succ_lt_succ v) (closedBall_subset_ball o q))).mpr l.le)
  have y : ‖(quad c)^[i+1] (f c)‖ ≤ K*‖f c‖ := (Ramified.as_ratio
    (h.simple_root (Nat.succ_lt_succ v) (mem_ball_self (p.trans_lt o)))).mp s
  linarith only [e i v,y,norm_pos_iff.mpr d]

end Branch

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
