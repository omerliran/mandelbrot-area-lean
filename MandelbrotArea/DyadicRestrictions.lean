module

public import MandelbrotArea.ReturnInverse
public import MandelbrotArea.InverseDomain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Complex quadratic-like returns at the period-doubling parameter

Take the full square-root preimage of the image of the inverse branch.
The real restrictive intervals stay inside the resulting source disks,
which gives nonescape of the critical point at every level.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

open Renorm

namespace Itinerary

@[expose] public def source (t : ℝ) (j : ℕ) :=
  squarePre (rev t j '' ball (0:ℂ) (targetRadius t j))

@[expose] public def little (t : ℝ) (j : ℕ) :=
  filled ((quad (-(t:ℂ)))^[2^j]) (source t j)

variable {t : ℝ} (v : Itinerary t)
include v

public lemma room (j : ℕ) : p j t < targetRadius t j := by
  obtain ⟨L,T,h⟩ := v.range j
  linarith [h.large,(v j).1]

public lemma core_target (j : ℕ) : core t j ⊆ ball 0 (targetRadius t j) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_le.mpr hx).trans_lt (v.room j)

public lemma core_source (j : ℕ) : core t j ⊆ source t j := by
  intro z hz
  obtain ⟨L,T,d⟩ := v.range j
  refine ⟨_,v.core_target j (v.maps j hz),?_⟩
  obtain ⟨x,hx,rfl⟩ := hz
  have s : x^2 ∈ segment j t :=
    ⟨sq_nonneg _,by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2⟩
  change rev _ _ _ = (x:ℂ)^2
  rw [phase_value,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
    d.rev_on_real (d.sub s),Complex.ofReal_pow]

public theorem restriction (j : ℕ) :
    QuadraticLike ((quad (-(t:ℂ)))^[2^j]) (source t j) (ball 0 (targetRadius t j)) := by
  obtain ⟨L,T,d⟩ := v.range j
  refine inverse_domain ((v j).1.trans (v.room j)) (r := max (-L) T)
    (max_lt (by linarith [d.innerL]) d.innerT) (iterate_entire _ _)
    (fun _ e ↦ (d.solve e).2.2) d.rev_inj
    (mem_ball_zero_iff.mp (v.core_target j (v.maps j (v.real_zero j)))) ?_
    (fun _ e ↦ (round_bound (d.solve e).1).le) ?_
  · rw [← time_succ,zero_start,reflected]
    simpa [p] using d.rev_on_real (d.sub start)
  · intro y hy z e
    rw [poly_value,e]
    exact (d.solve hy).2.1

public lemma core_little (j : ℕ) : core t j ⊆ little t j :=
  fun _ hx n ↦ v.core_source j ((v.maps j).iterate n hx)

public lemma critical_little (j : ℕ) : 0 ∈ little t j :=
  v.core_little j (v.real_zero j)

public theorem infinite : InfiniteReturns (-(t:ℂ)) := by
  have pow : StrictMono (fun j : ℕ ↦ (2:ℕ)^j) := pow_right_strictMono₀ (by decide)
  apply frequently_atTop.mpr
  intro n
  obtain ⟨j,hj⟩ := (pow.tendsto_atTop.eventually (eventually_gt_atTop n)).exists
  refine ⟨time j,?_,source t j,ball 0 (targetRadius t j),?_⟩
  · have := time_succ j
    omega
  · rw [time_succ]
    exact ⟨v.restriction j,v.critical_little j⟩

end Itinerary

public theorem dyadic_example :
    ∃! t, Itinerary t ∧ InfiniteReturns (-(t:ℂ)) ∧ (-(t:ℂ)) ∈ exceptional ∧ Ample (-(t:ℂ)) := by
  obtain ⟨t,v⟩ := exists_itinerary
  exact ⟨t,⟨v,v.infinite,v.coverage⟩,fun _ h ↦ h.1.unique v⟩

end
end MandelbrotArea.Periods.Doubling
