module

public import MandelbrotArea.RescaleCoherence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# A single set of logarithms for all earlier punctures
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Schottky Contacts
variable {Y Z W F G : ℂ → ℂ} {D H M η σ : ℝ}

variable {m₀ : Meeting}

@[expose] public def lifts (m : Meeting) (M : ℝ) : Set ℂ :=
  {x | x = 0 ∨ ∃ Y F, Strand m M Y F ∧ F m.c = x}

@[expose] public def Complete (m : Meeting) (M : ℝ) :=
  ∀ y, Earlier m.c m.n y → ∃ Y F, Strand m M Y F ∧ Y m.c = y

public lemma chart (h : Complete m₀ M) :
    ChartLogs m₀.c (m₀.g m₀.c) (lifts m₀ M) {y | Earlier m₀.c m₀.n y} := by
  intro y j
  obtain ⟨Y,F,s,rfl⟩ := h y j
  exact ⟨_,Or.inr ⟨_,_,s,rfl⟩,s.atPoint _ m₀.center⟩

public lemma coherent_lifts (a : Anchor m₀ M) :
    Coherent (lifts m₀ M) M (meshSize M m₀.H) := by
  have m : 0 ≤ M := by
    obtain ⟨_,_,t,_⟩ := a
    exact (norm_nonneg _).trans (t.bound _ m₀.center)
  have u : meshSize M m₀.H ≤ (fee M m₀.H + 1)*meshSize M m₀.H :=
    le_mul_of_one_le_left (meshSize_pos m _).le (by linarith only [fee_large (H:=m₀.H) m])
  refine ⟨Or.inl rfl,?_,?_⟩
  · rintro _ (rfl|⟨Y,F,s,rfl⟩)
    · simpa using m
    exact s.bound _ m₀.center
  rintro _ (rfl|⟨Y,F,s,rfl⟩) _ (rfl|⟨Z,G,t,rfl⟩) v
  · simp
  · rw [Complex.exp_zero,dist_comm] at v
    rw [dist_comm]
    linarith only [t.at_zero a (v.le.trans u)]
  · rw [Complex.exp_zero] at v
    linarith only [s.at_zero a (v.le.trans u)]
  exact s.match_logs t a v

public lemma unanchored (h : Complete m₀ M) (a : ¬Anchor m₀ M) (k : 2 ≤ K) (e : η ≤ 1) :
    closedBall m₀.c (dist (m₀.g m₀.c) m₀.c) ⊆
      Tube m₀.c {y | Earlier m₀.c m₀.n y} K η (dist (m₀.g m₀.c) m₀.c) := by
  intro z p
  have l := mem_closedBall.mp p
  refine ⟨l.trans (le_mul_of_one_le_left dist_nonneg (by linarith)),?_⟩
  intro y j
  obtain ⟨Y,F,s,rfl⟩ := h y j
  have v : ¬dist (Y m₀.c) m₀.c ≤ 2 * dist (m₀.g m₀.c) m₀.c :=
    fun t ↦ a ⟨_,_,s,t⟩
  exact (mul_le_of_le_one_left dist_nonneg e).trans (by
    linarith only [v,l,dist_triangle_left (Y m₀.c) m₀.c z,dist_comm z (Y m₀.c)])

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
