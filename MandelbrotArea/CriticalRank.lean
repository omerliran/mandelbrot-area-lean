module

public import MandelbrotArea.CriticalCluster
public import MandelbrotArea.UniformReturn
public import MandelbrotArea.WeakPower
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
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Selecting a nonempty group with upper and lower derivative bounds
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

variable {θ : ℝ}

public theorem rank (d : 1 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c}, InfiniteReturns c → ∀ {n r}, r ≤ 1 →
      ‖dyn c (n+1)‖ ≤ r → ∃ I : Finset ℕ, I ⊆ cluster c n r ∧ I.Nonempty ∧
      ∀ i ∈ I, r ≤ K*(I.card:ℝ)^θ*‖dyn c (i+1)‖ := by
  obtain ⟨K,k,h⟩ := Rank.select one_pos (show 1 < θ * 1 by linarith)
    (by norm_num : 0 < (1:ℝ)/32)
  refine ⟨K,k,?_⟩
  intro c s n r t p
  have v := (norm_pos_iff.mpr (s.nonzero (n+1))).trans_le p
  have b : 1/32 < ∑ i ∈ cluster c n r, (r/‖dyn c (i+1)‖)⁻¹^(1:ℝ) := by
    simp only [inv_div,Real.rpow_one,← Finset.sum_div]
    rw [lt_div_iff₀ v]
    linarith [cluster_mass s t p]
  obtain ⟨I,l,o,w⟩ := h (D:=fun i ↦ r/‖dyn c (i+1)‖) b
  exact ⟨I,l,o,fun i m ↦ (div_le_iff₀ (norm_pos_iff.mpr (s.nonzero (i+1)))).mp (w _ m)⟩

public theorem two_sided (d : 1 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c}, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ n, ‖critical n c‖ < δ ∧ ∃ I : Finset ℕ, I.Nonempty ∧
        ∀ i ∈ I, i ≤ n ∧ dist (critical i c) (critical n c) ≤ ‖critical n c‖/4 ∧
          ‖dyn c (i+1)‖ ≤ K ∧ 1 ≤ K*(I.card:ℝ)^θ*‖dyn c (i+1)‖ := by
  obtain ⟨K,k,w⟩ := rank d
  obtain ⟨V,y,z⟩ := Contraction.Carve.uniform_return
  let L := max 4 (max (4*K) V)
  have l : 4 ≤ L := le_max_left _ _
  have h : 4*K ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have f : V ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,by linarith,?_⟩
  intro c s δ p
  obtain ⟨n,a,b⟩ := (z c s δ p).exists
  refine ⟨n,a,?_⟩
  by_cases m : ‖dyn c (n+1)‖ ≤ 1/4
  · obtain ⟨I,j,o,t⟩ := w s (by norm_num : (1:ℝ)/4 ≤ 1) m
    refine ⟨I,o,?_⟩
    intro i u
    obtain ⟨i₀,h₀,d₀⟩ := Finset.mem_filter.mp (j u)
    refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp i₀),by linarith,by linarith,?_⟩
    linarith only [t _ u,mul_le_mul_of_nonneg_right h
      (show 0 ≤ (I.card:ℝ)^θ * ‖dyn c (i+1)‖ by positivity)]
  refine ⟨{n},Finset.singleton_nonempty n,?_⟩
  intro i h
  obtain rfl := Finset.mem_singleton.mp h
  refine ⟨le_rfl,by rw [dist_self]; positivity,b.le.trans f,?_⟩
  rw [Finset.card_singleton,Nat.cast_one,Real.one_rpow,mul_one]
  linarith only [m,mul_le_mul_of_nonneg_right l (norm_nonneg (dyn c (i+1)))]

end
end MandelbrotArea.Periods.Renorm.Visits
