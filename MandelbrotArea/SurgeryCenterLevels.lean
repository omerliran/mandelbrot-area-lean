module

public import MandelbrotArea.SurgeryPersist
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
# Periodic contacts along nearby finite orbits have genuine renormalizations
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Perturb

variable {W D A' : Set ℂ} {q : ℕ}


open Tower

public lemma follows (h : tracks c x n δ) (p : 0 < m)
    (l : point x 0 m = 0) (d : q ∣ m) (r : m ≤ n+1) (a : Level c q U W)
    (b : thickening δ (filled ((quad c)^[q]) U) ⊆ S) :
    (0:ℂ) ∈ filled ((quad x)^[q]) S := by
  have t : IsPeriodicPt (quad x) m 0 := l
  intro i
  rw [← iterate_mul,mul_comm q,← t.iterate_mod_apply]
  apply b
  have v : q ∣ i*q%m := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.mod_mod_of_dvd _ d,Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)])
  have k : (quad c)^[i*q%m] 0 ∈ filled ((quad c)^[q]) U := by
    obtain ⟨j,y⟩ := v
    rw [y,mul_comm q]
    exact a.multiple j
  exact mem_thickening_iff.mpr ⟨_,k,h _ ((Nat.mod_lt _ p).le.trans r)⟩

public lemma tracks_parameter (h : tracks c x n δ) : x ∈ ball c δ := by
  simpa only [mem_ball,point,zero_start,critical,id_eq] using
    h (0+1) (Nat.succ_le_succ (Nat.zero_le n))

/-- The smaller source is common to all the periodic parameters.
The translated-overlap property follows from the automatic level theorem. -/
public theorem retained (u : InfiniteReturns c) (a : Level c q U W) :
    ∃ (A : Set ℂ) (ε : ℝ), 0 < ε ∧ closure A ⊆ U ∧
      thickening ε (filled ((quad c)^[q]) U) ⊆ A ∧
      ∀ {x n m}, tracks c x n ε → 0 < m → m ≤ n+1 → point x 0 m = 0 →
        q ∣ m ∧ ∃ D, closure U ⊆ D ∧ Level x q A D := by
  obtain ⟨A,η,p,d,k,h⟩ := family a
  obtain ⟨δ,buf⟩ := buffer u a
  let ε := min δ η
  have s : thickening ε (filled ((quad c)^[q]) U) ⊆ A := by
    intro y r
    obtain ⟨z,v,t⟩ := mem_thickening_iff.mp r
    exact k (mem_thickening_iff.mpr ⟨_,v,t.trans_le (min_le_right _ _)⟩)
  refine ⟨A,ε,lt_min buf.pos p,d,s,fun {x n m} t l r v ↦ ?_⟩
  have y := buf.divides (t.mono (min_le_left _ _)) r (by rw [v,norm_zero]; exact buf.pos)
  obtain ⟨D,m₀,g⟩ := h _ (tracks_parameter (t.mono (min_le_right _ _)))
  exact ⟨y,D,m₀,Envelope.level a.period g (follows t l v y r a s)⟩

public theorem center_level (u : InfiniteReturns c) (a : Level c q U W) :
    ∃ (A : Set ℂ) (ε : ℝ), 0 < ε ∧ closure A ⊆ U ∧
      ∀ {x n}, tracks c x n ε → dyn x n = 0 →
        (∃ D, closure U ⊆ D ∧ Level x q A D) ∧
        ∃ V : ↑components, (central V).val = x ∧ q ∣ period V ∧ period V ≤ n := by
  obtain ⟨A,ε,p,d,_,y⟩ := retained u a
  refine ⟨A,ε,p,d,fun {x n} t h ↦ ?_⟩
  obtain ⟨V,rfl,l⟩ := center_of_vanishing h
  have k := y t (period_pos V) (l.trans (Nat.le_succ _)) (central_point V)
  exact ⟨k.2,V,rfl,k.1,l⟩

end Perturb

end
end MandelbrotArea.Periods.Surgery
