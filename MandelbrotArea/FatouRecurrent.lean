module

public import MandelbrotArea.FatouBlock
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All exceptional area is carried by recurrent critical orbits on Julia sets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

public theorem returns (a : c ∈ M) (u : Repelling c) (d : ¬Expanding c) :
    (0:ℂ) ∈ closure (post c) :=
  by_contra fun k ↦ d (expanding (nonrecurrent a u k))

public theorem late (u : Repelling c) (d : (0:ℂ) ∈ closure (post c)) (p : 0 < ε) :
    ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < ε := by
  refine frequently_atTop.mpr fun n ↦ ?_
  let K := (fun i ↦ critical i c) '' Iio n
  have r : K.Finite := (finite_Iio n).image _
  have l : (0:ℂ) ∉ K := by
    rintro ⟨i,_,e⟩
    simp only [critical_eq] at e
    exact no_hit u i e
  obtain ⟨x,⟨a,b⟩,⟨i,rfl⟩⟩ := mem_closure_iff.mp d _ (isOpen_ball.inter r.isClosed.isOpen_compl)
    ⟨mem_ball_self p,l⟩
  exact ⟨i,le_of_not_gt fun t ↦ b (mem_image_of_mem _ t),mem_ball_zero_iff.mp a⟩

/-- In particular this includes parameters for which the location of
the critical point relative to the Julia set was not specified. -/
public theorem nonrecurrent_null :
    volume {c : ℂ | c ∈ exceptional ∧ (0:ℂ) ∉ closure (post c)} = 0 := by
  have v := (ae_restrict_iff' exceptional_measurable).mp SummableOrbit.ae_no_expansion
  have j : ∀ᵐ c : ℂ ∂volume, c ∉ neutral := by simpa [ae_iff] using neutral_null
  refine measure_mono_null ?_ (ae_iff.mp (v.and j))
  exact fun _ t e ↦ t.2 (returns t.1.1 (repelling_of_exceptional t.1 e.2) (e.1 t.1))

@[expose] public def recurrentPart : Set ℂ :=
  {c | c ∈ residual ∧ ¬Expanding c ∧ (0:ℂ) ∈ frontier (body c) ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < ε}

public theorem ae_recurrence : exceptional =ᵐ[volume] recurrentPart := by
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_residual,
    (ae_restrict_iff' exceptional_measurable).mp SummableOrbit.ae_no_expansion] with c r v
  constructor
  · intro h
    have w := r.mp h
    have u := w.2.1
    exact ⟨w,v h,on_julia h.1 u,fun _ l ↦ late u (returns h.1 u (v h)) l⟩
  exact fun h ↦ r.mpr h.1

public theorem area_recurrence : volume exceptional = volume recurrentPart :=
  measure_congr ae_recurrence

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
