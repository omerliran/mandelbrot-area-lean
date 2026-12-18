module

public import MandelbrotArea.SurgeryYoungerTransfer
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
# Application to a disk containing only one period, with no bound on the number of centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


@[expose] public def Only (c : ℂ) (H : ↑components) (δ : ℝ) (m : ℕ) :=
  ∀ G : ↑components, period G ≤ period H+m →
    dist c (central G).val < (1+δ)*dist c (central H).val → period G = period H

namespace Only
variable (U₀ : Only c H δ m)
include U₀

public lemma divides (h : x ∈ ball c ((1+δ)*dist c (central H).val))
    (w : i < period H+m) (v : critical i x = 0) : period H ∣ i+1 := by
  obtain ⟨G,rfl,j⟩ := LocalSize.hit v
  have l := (Nat.le_of_dvd (Nat.succ_pos _) j).trans w
  rw [U₀ G l (by rwa [dist_comm,← mem_ball])] at j
  exact j

public lemma early : Schottky.clear c ((1+δ)*dist c (central H).val) (period H-1) := by
  intro x h i w v
  have j := Nat.le_of_dvd (Nat.succ_pos _) (U₀.divides h (by omega) v)
  omega

public lemma late (a : m < period H) (j : i < m)
    (h : x ∈ ball c ((1+δ)*dist c (central H).val)) :
    critical (period H+i) x ≠ 0 := by
  intro w
  have u := U₀.divides h (by omega) w
  rw [add_assoc,Nat.dvd_add_right (dvd_refl _)] at u
  have t := Nat.le_of_dvd (Nat.succ_pos _) u
  omega

public theorem window (s : c ∉ attracting) (p : 0 < δ) (a : m < period H) :
    Window c ((1+δ)*dist c (central H).val) (2/δ) (period H-1) m := by
  have q : period H-1+1 = period H := by omega
  refine ⟨by omega,U₀.early,?_,(central H).val,dist c (central H).val,
    δ*dist c (central H).val,?_,by rw [mem_closedBall,dist_comm],(central_hit H).hit⟩
  · rw [q]
    exact fun _ j _ h ↦ U₀.late a j h
  have d := center_dist_pos s H
  exact ⟨by positivity,by linarith only,by field_simp; exact le_rfl⟩

end Only

public theorem period_bound (p : 0 < δ) (a : 1 ≤ A) (q : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c H m}, c ∉ attracting → Only c H δ m →
      m < period H → Low c A m → Comparison c C (period H) m → ‖dyn c (period H)‖ ≤ B := by
  obtain ⟨B,l,v⟩ := bounded (2/δ) a q
  refine ⟨B,l,fun {c H m} s h t j b ↦ ?_⟩
  have y := v s (h.window s p t) j
  rw [Nat.sub_add_cancel (period_pos H)] at y
  exact y b

end Younger

end
end MandelbrotArea.Periods.Surgery
