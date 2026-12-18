module

public import MandelbrotArea.SurgeryFrameDisk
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
# A return-only version of the parameter contact test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

public lemma Frame.divides (e : Frame c q U δ x m B) (buf : Gate c q U δ)
    (l : j ≤ m*q) (z : point x 0 j = 0) : q ∣ j := by
  by_contra d
  have p := buf.period_pos'
  have t : 0 < j%q := Nat.pos_of_ne_zero fun h ↦ d (Nat.dvd_of_mod_eq_zero h)
  have v := Nat.le_of_mul_le_mul_right ((blocks_le q j).trans l) p
  have y := buf.avoid _ t (Nat.mod_lt _ p) x e.near _ (e.orbit _ v)
  have k : point x (point x 0 (j/q*q)) (j%q) = 0 := by
    rw [point,point,← iterate_add_apply,mul_comm (j/q),Nat.mod_add_div]
    exact z
  rw [k,norm_zero] at y
  exact buf.pos.not_ge y

public lemma central_point (V : ↑components) : point (central V).val 0 (period V) = 0 := by
  have l := period_pos V
  conv_lhs => rw [show period V=period V-1+1 by omega,point,zero_start]
  exact (Visits.central_hit V).hit

public lemma Frame.lands (e : Frame c q U δ x m B) (buf : Gate c q U δ) :
    (∃ i ≤ m, 0 < i ∧ point x 0 (i*q) = 0) ↔
      ∃ V : ↑components, (central V).val = x ∧ q ∣ period V ∧ period V ≤ m*q := by
  have p := buf.period_pos'
  constructor
  · rintro ⟨i,l,a,h⟩
    obtain ⟨k,t⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos a p).ne'
    rw [t,point,zero_start] at h
    obtain ⟨V,rfl,g⟩ := Visits.LocalSize.hit h
    have ll := Nat.mul_le_mul_right q l
    rw [t] at ll
    have y := (Nat.le_of_dvd (Nat.succ_pos _) g).trans ll
    exact ⟨V,rfl,e.divides buf y (central_point V),y⟩
  rintro ⟨V,rfl,⟨i,d⟩,l⟩
  rw [mul_comm] at d
  refine ⟨i,Nat.le_of_mul_le_mul_right (d ▸ l) p,?_,?_⟩
  · have t := period_pos V
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at d
    omega
  rw [← d]
  exact central_point V

public theorem return_iff (u : InfiniteReturns c) (a : Level c q U W)
    (buf : Gate c q U δ) : reachable c ↔
      ∃ B s, 1 ≤ B ∧ 0 < s ∧ s < 1 ∧ ∃ᶠ m in atTop,
        ∃ f, disk c q U δ m B f ∧ ∃ w, ‖w‖ < s ∧
          ∃ i ≤ m, 0 < i ∧ point (f w) 0 (i*q) = 0 := by
  rw [equivalent u a buf]
  constructor
  · rintro ⟨B,s,b,p,l,h⟩
    refine ⟨B,s,b,p,l,h.mono ?_⟩
    rintro m ⟨f,d,w,v,g⟩
    exact ⟨f,d,w,v,((d.2.2.2 w (mem_ball_zero_iff.mpr (v.trans l))).lands buf).mpr g⟩
  rintro ⟨B,s,b,p,l,h⟩
  refine ⟨B,s,b,p,l,h.mono ?_⟩
  rintro m ⟨f,d,w,v,g⟩
  exact ⟨f,d,w,v,((d.2.2.2 w (mem_ball_zero_iff.mpr (v.trans l))).lands buf).mp g⟩

end Tower

end
end MandelbrotArea.Periods.Surgery
