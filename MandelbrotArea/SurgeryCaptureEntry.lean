module

public import MandelbrotArea.SurgeryCaptureScale
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Exponential entry of the actual critical point into a periodic-point chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Capture

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


namespace Large

variable (d : Large c p n g U)
include d

public lemma divides (h : critical i c ∈ U) : n+1 ∣ i+1 := by
  have s := d.phase
  have a := d.basin _ h
  rw [← zero_start] at a
  have w : IsPeriodicPt (quad c) (i+1) p := tendsto_nhds_unique (s.selected.forth (i+1)) a
  have t := w.minimalPeriod_dvd
  rwa [layer_minimal s.exact_period s.cycle] at t

public theorem entry (h : r ≤ 1) (j : 2*‖mulAt c p (n+1)‖^k < r) :
    (quad c)^[(n+1)*k] 0 ∈ g '' ball 0 r := by
  obtain ⟨i,m,u⟩ := d.hit h j
  have v : g '' ball 0 r ⊆ U := image_subset_iff.mpr (d.chart.bij.mapsTo.mono_left (ball_subset_ball h))
  obtain ⟨l,e⟩ := d.divides (v u)
  have t : l ≤ k := le_of_mul_le_mul_left (e ▸ (show i+1 ≤ (n+1)*k from m)) (Nat.succ_pos n)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [mul_add,← e,Nat.add_comm,iterate_add_apply,zero_start,iterate_mul]
  exact (d.stable_inner h).iterate a u

public theorem coordinate (t : 2*‖mulAt c p (n+1)‖^k < 1) :
    ∃ z ∈ Renorm.disk, ‖z‖ ≤ 2*‖mulAt c p (n+1)‖^k ∧
      g z = (quad c)^[(n+1)*k] 0 := by
  obtain ⟨z,v,e⟩ := d.entry le_rfl t
  refine ⟨z,v,?_,e⟩
  by_contra! l
  obtain ⟨y,b,f⟩ := d.entry (mem_ball_zero_iff.mp v).le l
  have q : y = z := d.chart.bij.injOn (ball_subset_ball (mem_ball_zero_iff.mp v).le b)
    v (f.trans e.symm)
  subst y
  exact (lt_irrefl ‖z‖) (mem_ball_zero_iff.mp b)

end Large

end Capture

end
end MandelbrotArea.Periods.Surgery
