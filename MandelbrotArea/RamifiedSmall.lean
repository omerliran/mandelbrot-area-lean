module

public import MandelbrotArea.RamifiedLimit
import Ray.Analytic.Log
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# First entrances of backward orbits and their parameter disks at every infinite tower
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public lemma root (c y : ℂ) : ∃ z, quad c z = y := by
  rcases eq_or_ne y c with rfl|k
  · exact ⟨0,by simp [quad]⟩
  have a : AnalyticOnNhd ℂ (fun _ ↦ y-c) (ball (0:ℂ) 8) := analyticOnNhd_const
  obtain ⟨g,_,_,t⟩ := a.exists_root (fun _ _ ↦ sub_ne_zero.mpr k) (by decide : (2:ℕ) ≠ 0)
  exact ⟨g 0,by rw [quad,← t _ zero_disk,sub_add_cancel]⟩

public lemma small (s : InfiniteReturns c) (p : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ z, ‖z‖ < r ∧ (quad c)^[n] z = 0 := by
  obtain ⟨i,h⟩ := Recurrence.recurrent s (by positivity : 0 < r / 10^62)
  have w : Outside c (i+1) (1/2) := by
    intro H _ w m z
    apply s.exceptional_mem.2
    change c ∈ attracting
    rw [← components_cover,← z]
    apply mem_iUnion.mpr
    refine ⟨H,?_⟩
    rw [← Dirichlet.image]
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith),rfl⟩
  obtain ⟨y,⟨j,_,v⟩,l⟩ := Contraction.Carve.Clearance.earlier w (by norm_num) le_rfl
    (Nat.lt_succ_self _)
  obtain ⟨z,rfl⟩ := root c y
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at l
  have t := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
  refine ⟨j+1,Nat.succ_pos _,z,?_,v⟩
  apply lt_of_pow_lt_pow_left₀ 2 p.le
  linarith only [l,t,sq_pos_of_pos p]

@[expose] public def First (c z : ℂ) (n : ℕ) :=
  0 < n ∧ (quad c)^[n] z = 0 ∧
    ∀ (j : ℕ), 0 < j → j < n → ∀ y, (quad c)^[j] y = 0 → ‖z‖ ≤ ‖y‖

public theorem first (s : InfiniteReturns c) (p : 0 < r) :
    ∃ n z, First c z n ∧ ‖z‖ < r := by
  classical
  have h := small s p
  obtain ⟨l,z,w,e⟩ := Nat.find_spec h
  refine ⟨_,z,⟨l,e,?_⟩,w⟩
  intro j u v y d
  exact le_of_not_gt (fun t ↦ Nat.find_min h v ⟨u,y,t.trans w,d⟩)

public lemma First.ok (h : First c z n) : comparable c z n 1 := by
  intro j b
  rw [one_mul]
  by_cases l : j = 0
  · simp [l]
  exact h.2.2 (n-j) (by omega) (by omega) _ (by
    rw [← iterate_add_apply,Nat.sub_add_cancel b.le,h.2.1])

public theorem no_short_small (s : InfiniteReturns c) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {z}, 0 < n → (quad c)^[n] z = 0 → ‖z‖ < r → N ≤ n := by
  have b : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ Finset.range N, (quad c)^[i+1] z ≠ 0 :=
    (Finset.eventually_all _).mpr fun i _ ↦
      (Envelope.entire c (i+1)).continuous.continuousAt.eventually_ne
        (by rw [zero_start]; exact s.no_center i)
  obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp b
  refine ⟨r,p,?_⟩
  rintro (_|n) z h e v
  · omega
  exact le_of_not_gt (fun l ↦ k (mem_ball_zero_iff.mpr v) n
    (Finset.mem_range.mpr (by omega)) e)

end
end MandelbrotArea.Periods.Ramified
