module

public import MandelbrotArea.CenterGapCircle
public import MandelbrotArea.CenterGapPacking
public import MandelbrotArea.CenterGapCycles
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A uniform multiplier gap for competing cycles at quadratic centers
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.CenterGap
noncomputable section

open MandelbrotArea.Univalent Renorm
variable {c x y z a b u v w μ : ℂ} {D L M R r t s ε δ : ℝ} {n k m p q i j : ℕ}
  {B X : Set ℂ} {f g F G : ℂ → ℂ}


private lemma threshold (N : ℕ) :
    ∃ t : ℝ, 1 < t ∧ t ≤ 2 ∧ t ^ N ≤ 2 := by
  have lim : Tendsto (fun t : ℝ ↦ t ^ N) (𝓝[>] 1) (𝓝 1) := by
    have h : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_pow] using h.pow N
  have lo : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 1, t < 2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  have q : ∀ᶠ t : ℝ in 𝓝[>] 1, t^N < 2 := lim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨t,p,u,v⟩ := (lo.and (hi.and q)).exists
  exact ⟨t,p,u.le,v.le⟩

/-- Uniform multiplier gap at centers. The bound is independent of the
parameter and both periods. The critical orbit need only return in at
most the exact period of the competing cycle. -/
public theorem uniform :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c a : ℂ} {p q : ℕ}, 0 < q → q ≤ p →
      (quad c)^[q] 0 = 0 → ExactMark c a p → mulAt c a p ≠ 0 →
      1 + ε ≤ ‖mulAt c a p‖ := by
  obtain ⟨m,mp,count⟩ := packing
  obtain ⟨N,force⟩ := crowded m mp
  obtain ⟨t,tp,t2,pow⟩ := threshold N
  refine ⟨t-1,sub_pos.mpr tp,?_⟩
  intro c a p q hq qp hc ex ne
  obtain ⟨gt,X,B,r,nonempty,size,marks,zero,data⟩ := cycle_data hq qp hc ex ne
  by_contra! small
  have hi : ‖mulAt c a p‖ ≤ t := by linarith
  have hN := (pow_le_pow_left₀ (norm_nonneg _) hi N).trans pow
  refine count X B r nonempty size (fun x hx ↦ (data x hx).2.2.1) ?_ ?_
  · intro x hx y hy neq
    obtain ⟨fix,e,pos,away,_⟩ := data x hx
    rw [dist_comm]
    exact quadratic_separation pos away fix (e.symm ▸ gt)
      (e.symm ▸ hi.trans t2) (data y hy).1 (Ne.symm neq)
  intro x hx
  obtain ⟨fix,e,pos,away,b,hb,eq⟩ := data x hx
  exact force pos away eq marks (zero _ hb) fix (e.symm ▸ gt.le) (e.symm ▸ hN)

/-- In particular the derivative of the first return is separated from
the unit circle for every other cycle of the same exact period. -/
public theorem same_period :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c a : ℂ} {p : ℕ}, 0 < p →
      ExactMark c 0 p → ExactMark c a p →
      (∀ i < p, (quad c)^[i] a ≠ 0) →
      1 + ε ≤ ‖deriv ((quad c)^[p]) a‖ := by
  obtain ⟨ε,ep,gap⟩ := uniform
  refine ⟨ε,ep,?_⟩
  intro c a p hp hc ex other
  rw [(state c a p).2.deriv]
  apply gap hp le_rfl hc.1 ex
  intro h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨i,hi,z,_⟩ := hit_zero n h
  exact other i hi z

end
end MandelbrotArea.Periods.CenterGap
