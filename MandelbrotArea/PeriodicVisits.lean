module

public import MandelbrotArea.PeriodicTube
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transferring the estimate on individual points to entire cycles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

open scoped Classical

public lemma fixed_inj (p : 0 < n) (v : i ≤ n) :
    InjOn ((quad c)^[i]) (fixed c n) := by
  intro x m y b t
  have a := congrArg ((quad c)^[n-i]) t
  rwa [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel v,
    (fixed_iff p).mp m,(fixed_iff p).mp b] at a

public lemma turn_mass (p : 0 < n) (v : i ≤ n) (S : Set ℂ) :
    localMass c (((quad c)^[i]) ⁻¹' S) n ≤ localMass c S n := by
  let A := ((quad c)^[i]) ⁻¹' S
  let I := (fixed c n).filter (· ∈ A)
  have d : I.image ((quad c)^[i]) ⊆ (fixed c n).filter (· ∈ S) := by
    intro y m
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨h,b⟩ := Finset.mem_filter.mp h
    have e : IsPeriodicPt (quad c) n z := (fixed_iff p).mp h
    exact Finset.mem_filter.mpr ⟨(fixed_iff p).mpr (e.apply_iterate i).eq,b⟩
  have e := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z ↦ (‖mulAt c z n‖⁻¹)^2) d
    (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image ((fixed_inj p v).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))] at e
  refine le_trans (le_of_eq (Finset.sum_congr (show _ = I from rfl) ?_)) e
  intro z m
  have h : point c z n = z := (fixed_iff p).mp (Finset.mem_filter.mp m).1
  change _ = (‖mulAt c (point c z i) n‖⁻¹)^2
  rw [NeutralCycle.weight_turn p h]

@[expose] public def hits (c : ℂ) (S : Set ℂ) (n : ℕ) :=
  ⋃ i ∈ Finset.range n, (quad c)^[i] ⁻¹' S

public theorem visit_bound (p : 0 < n) (S : Set ℂ) :
    localMass c (hits c S n) n ≤ n*localMass c S n := by
  refine (mass_cover (W:=fun i ↦ (quad c)^[i] ⁻¹' S) (I:=Finset.range n) (fun _ _ d ↦ d)).trans ?_
  have e := Finset.sum_le_card_nsmul (Finset.range n)
    (fun i ↦ localMass c ((quad c)^[i] ⁻¹' S) n) (localMass c S n)
    (fun i h ↦ turn_mass p (Finset.mem_range.mp h).le S)
  rwa [Finset.card_range,nsmul_eq_mul] at e

public lemma visit_point (p : 0 < n) (v : z ∈ fixed c n) (d : z ∈ hits c S n) :
    (‖mulAt c z n‖⁻¹)^2 ≤ localMass c S n := by
  obtain ⟨i,_,b⟩ := mem_iUnion₂.mp d
  have e : IsPeriodicPt (quad c) n z := (fixed_iff p).mp v
  have t : point c z i ∈ (fixed c n).filter (· ∈ S) :=
    Finset.mem_filter.mpr ⟨(fixed_iff p).mpr (e.apply_iterate _).eq,b⟩
  rw [← NeutralCycle.weight_turn p (show point c z n = z from e) i]
  exact Finset.single_le_sum (f:=fun x ↦ (‖mulAt c x n‖⁻¹)^2) (fun _ _ ↦ sq_nonneg _) t

public theorem Labels.outside {W : ℕ → Set ℂ} (d : Labels c q U W)
    (p : 0 < n) (v : z ∈ fixed c n) (b : ¬(q ∣ n ∧ z ∈ tower c q U)) :
    z ∈ hits c (tube c q W)ᶜ n := by
  have e : IsPeriodicPt (quad c) n z := (fixed_iff p).mp v
  by_contra h
  apply b (d.trapped _ p e)
  intro k
  by_contra t
  apply h
  refine mem_iUnion₂.mpr ⟨k%n,Finset.mem_range.mpr (Nat.mod_lt _ p),?_⟩
  rw [mem_preimage,e.iterate_mod_apply]
  exact t

end
end MandelbrotArea.Periods.Susceptibility
