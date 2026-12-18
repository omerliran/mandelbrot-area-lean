module

public import MandelbrotArea.SurgeryFullTube
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Any earlier center in the lifted tube has compatible period and an actual level
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


public lemma unbranched (a : QuadraticLike ((quad x)^[q]) S D)
    (b : z ∈ S) (p : 0 < i) (l : i < q) : point x z i ≠ 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨φ,ψ,h⟩ := a.charts
  obtain ⟨w,m,rfl⟩ := h.source.bij.surjOn b
  have r : w^2 ∈ Renorm.disk := mem_ball_zero_iff.mpr
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp m) (by decide))
  have d := h.track_nonzero (show i < n by omega) r
  rwa [track,comp_apply,h.tail_value m,← iterate_succ_apply] at d

public theorem divides_early (a : QuadraticLike ((quad x)^[q]) S D)
    (p : 0 < q) (l : n ≤ m*q) (z : point x 0 n = 0)
    (h : ∀ i < m, point x 0 (i*q) ∈ S) :
    q ∣ n := by
  by_contra t
  have d : 0 < n%q := Nat.pos_of_ne_zero fun e ↦ t (Nat.dvd_of_mod_eq_zero e)
  have v : n/q*q < n := by
    have k := Nat.mod_add_div n q
    rw [mul_comm q] at k
    omega
  have y := Nat.lt_of_mul_lt_mul_right (v.trans_le l)
  apply unbranched a (h _ y) d (Nat.mod_lt _ p)
  rwa [point,point,← iterate_add_apply,mul_comm (n/q),Nat.mod_add_div]

public theorem early_center (a : Perturb.Fixed c q U S η) (d : 1 < q)
    (h : ∀ i < m, point x 0 (i*q) ∈ S) (y : x ∈ ball c η)
    (t : dyn x (m*q) = 0) :
    (∃ D, closure U ⊆ D ∧ Level x q S D) ∧
    ∃ V : ↑components, (central V).val = x ∧ q ∣ period V ∧ period V ≤ m*q := by
  obtain ⟨V,rfl,p⟩ := center_of_vanishing t
  obtain ⟨D,k,g⟩ := a.vary _ y
  have z := Tower.central_point V
  have v := divides_early g (by omega : 0 < q) p z h
  refine ⟨⟨D,k,Envelope.level d g ?_⟩,V,rfl,v,p⟩
  obtain ⟨j,e⟩ := v
  rw [mul_comm] at e
  have l : j ≤ m := Nat.le_of_mul_le_mul_right (e ▸ p) (by omega : 0 < q)
  have b : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp [period_pos V |>.ne'] at e)
  have s : IsPeriodicPt ((quad (central V).val)^[q]) j 0 := by
    change ((quad (central V).val)^[q])^[j] 0 = 0
    rw [← iterate_mul,mul_comm q,← e]
    exact z
  intro n
  rw [← s.iterate_mod_apply,← iterate_mul,mul_comm q]
  exact h _ ((Nat.mod_lt _ b).trans_le l)

end Terminal

end
end MandelbrotArea.Periods.Surgery
