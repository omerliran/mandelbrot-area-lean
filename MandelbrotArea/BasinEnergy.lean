module

public import MandelbrotArea.EvenRadius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An all-period energy constraint

For a superattracting first return the estimate reads
  2 ∑_{j<n} |Dⱼ|² + |Dₙ|² ≤ (area(K)/π) |Dₙ|⁴.
The coefficients for a nonzero multiplier are explicit.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

@[expose] public def energy (c : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ‖dyn c i‖^2

open MeasureTheory

@[expose] public def fraction (c : ℂ) := volume.real (trappedSet c)/π

public lemma fraction_le (c : ℂ) : fraction c ≤ 1 := by
  rw [fraction,div_le_iff₀ Real.pi_pos,one_mul]
  exact trapped_area c

private lemma arithmetic {a b d t e x : ℝ} (y : 0 ≤ e) (s : a^2 ≤ b*d*t)
    (l : 2*t^4*e + t^2 ≤ x) :
    2*a^8*e + a^4*(b*d)^2 ≤ x*(b*d)^4 := by
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) s 2) (sq_nonneg (b*d))
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) s 4) y
  linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ (b*d)^4 by positivity)]

namespace Phase
variable (h : Phase c p n)
include h

public theorem packing :
    2*(1-‖mulAt c p (n+1)‖^2)^8*energy c n +
      (1-‖mulAt c p (n+1)‖^2)^4*‖dyn c n‖^2 ≤ fraction c * ‖dyn c n‖^4 := by
  have u := near_one ‖mulAt c p (n+1)‖
  have d := near_one ‖dyn c n‖
  have y : Tendsto (fun k : ℝ ↦ 1-(k*‖mulAt c p (n+1)‖)^2)
      (𝓝[>] 1) (𝓝 (1-‖mulAt c p (n+1)‖^2)) := tendsto_const_nhds.sub (u.pow 2)
  apply le_of_tendsto_of_tendsto
    ((((y.pow 8).const_mul 2).mul_const (energy c n)).add ((y.pow 4).mul (d.pow 2)))
    ((d.pow 4).const_mul (fraction c))
  filter_upwards [self_mem_nhdsWithin,u.eventually (gt_mem_nhds h.multiplier_lt)] with k hk small
  obtain ⟨U,V,φ,ψ,a,t,r⟩ := h.radius_even hk small
  exact arithmetic (by unfold energy; positivity) r (Cover.packing ⟨a,h,t⟩)

end Phase

public theorem energy_bound (l : c ∈ layer (n+1)) (h : Attracts c p (n+1)) :
    2*(1-‖mulAt c p (n+1)‖^2)^8*energy c n +
      (1-‖mulAt c p (n+1)‖^2)^4*‖dyn c n‖^2 ≤ fraction c * ‖dyn c n‖^4 := by
  obtain ⟨y,a,d,t⟩ := critical_phase h
  rw [← t]
  exact Phase.packing ⟨l,a,d⟩

public theorem energy_sharp (l : c ∈ layer (n+1)) (h : Attracts c p (n+1)) :
    2*(1-‖mulAt c p (n+1)‖^2)^8*energy c n +
      (1-‖mulAt c p (n+1)‖^2)^4*‖dyn c n‖^2 ≤ ‖dyn c n‖^4 := by
  exact (energy_bound l h).trans (mul_le_of_le_one_left (by positivity) (fraction_le c))

public theorem center_energy (e : critical n c = 0) (v : ∀ j < n, critical j c ≠ 0) :
    2*energy c n + ‖dyn c n‖^2 ≤ fraction c * ‖dyn c n‖^4 := by
  let a : ↑centers := ⟨c,n,e⟩
  have d := index_spec a
  have b : index a = n := by
    rcases lt_trichotomy (index a) n with l|l|l
    · exact (v _ l d.1).elim
    · exact l
    · exact (d.2 _ l e).elim
  have l : c ∈ layer (n+1) := by
    rw [← b,show index a+1 = period (componentOf a) from Nat.sub_add_cancel (period_pos _)]
    exact period_spec _ (center_mem a)
  have t : mulAt c 0 (n+1) = 0 := (orbit_from_zero c n).2
  have h : Attracts c 0 (n+1) :=
    ⟨Nat.succ_pos _,(zero_start c _).trans e,mulAt c 0 (n+1),(state _ _ _).2,by simp [t]⟩
  simpa [t] using energy_bound l h

public theorem center_growth (e : critical n c = 0) (v : ∀ j < n, critical j c ≠ 0)
    (l : n ≠ 0) : 2 ≤ ‖dyn c n‖^2 := by
  have b : 1 ≤ energy c n := by
    have a := Finset.single_le_sum (f := fun i ↦ ‖dyn c i‖^2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_range.mpr (Nat.pos_of_ne_zero l))
    simpa [energy,show dyn c 0 = 1 from rfl] using a
  have a := (center_energy e v).trans (mul_le_of_le_one_left (by positivity) (fraction_le c))
  by_contra! t
  nlinarith [mul_pos (sub_pos.mpr t) (show 0 < ‖dyn c n‖^2 + 1 by positivity)]

end
end MandelbrotArea.Periods.ReturnJet
