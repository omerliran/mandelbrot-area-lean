module

public import MandelbrotArea.BackwardPersistence
public import MandelbrotArea.DenseScore
import Mathlib.Tactic.NormNum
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

/-!
# Transferring every strict failure of a finite landing bound to infinite towers
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section
variable {x y b c t u v r s a l h : ℝ} {n i j q : ℕ} {z w : ℂ}

open Renorm
open scoped ENNReal

@[expose] public def Small (c : ℂ) (n : ℕ) (r : ℝ) :=
  ∃ z : ℂ, (quad c)^[n] z = 0 ∧ ‖mulAt c z n‖ < r

@[expose] public def Towers (n : ℕ) (r : ℝ) :=
  {c : ℂ | c ∈ frontier M ∧ PrimitiveInfinite c ∧ InfiniteReturns c ∧ Ample c ∧ Small c n r}

public theorem transfer {a : ℂ} (p : a ∈ frontier M) (h : Small a n r) :
    (1:ℝ≥0∞)/57 ≤ dimH (Towers n r) := by
  obtain ⟨z,h,m⟩ := h
  obtain ⟨ε,e,k⟩ := Metric.eventually_nhds_iff.mp (open_landing h m)
  refine (Renorm.Landing.strong_dimension p e 0).trans (dimH_mono ?_)
  rintro c ⟨u,⟨w,b,l,_⟩,_⟩
  exact ⟨w,b,b.unbounded.infinite,l,k u⟩

public theorem exists_tower {a : ℂ} (p : a ∈ frontier M) (h : Small a n r) :
    (Towers n r).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro t
  have e := transfer p h
  rw [t,dimH_empty] at e
  exact (not_lt_of_ge e) (ENNReal.div_pos one_ne_zero (by simp))

public theorem tower_obstruction :
    (1:ℝ≥0∞)/57 ≤ dimH (Towers 5 (1999/2000)) := by
  obtain ⟨_,_,_,h,_,m⟩ := obstruction
  exact transfer h m

public theorem unit_false :
    ¬∀ (c : ℂ), InfiniteReturns c → ∀ z : ℂ, (quad c)^[5] z = 0 → 1 ≤ ‖mulAt c z 5‖ := by
  intro e
  obtain ⟨_,_,_,h,_,m⟩ := obstruction
  obtain ⟨c,_,_,l,_,z,k,j⟩ := exists_tower (n := 5) (r := 1999/2000) h m
  exact (not_lt_of_ge (e c l z k)) (j.trans (by norm_num))

public theorem boundary_iff :
    (∀ c ∈ frontier M, ∀ z : ℂ, (quad c)^[n] z = 0 → r ≤ ‖mulAt c z n‖) ↔
    (∀ c ∈ frontier M, PrimitiveInfinite c → Ample c →
      ∀ z : ℂ, (quad c)^[n] z = 0 → r ≤ ‖mulAt c z n‖) := by
  refine ⟨fun p c h _ _ ↦ p c h,fun q c h z e ↦ ?_⟩
  by_contra! s
  obtain ⟨a,u,v,_,b,w,m,k⟩ := exists_tower (n := n) (r := r) h ⟨z,e,s⟩
  exact k.not_ge (q a u v b w m)

end
end MandelbrotArea.Periods.Backward
