module

public import MandelbrotArea.RimReturnGapLocalStep
public import MandelbrotArea.RescaleConnected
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
# Uniform transport through paths with the floor restricted to bounded values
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

public lemma Test.adjust (h : Test f z R r A B) (p : 0 < r) (q : 0 < R)
    (a : A ≤ C) (e : 0 ≤ C) (b : C ≤ B) :
    Test f z R r C C :=
  fun m ↦ (h (m.raise p (pow_le_pow_left₀ e b 3))).raise p q a

public lemma increasing (a : 1 ≤ A) (u : i ≤ j) : inflate A i ≤ inflate A j := by
  induction j, u using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (inflate_base a j)

/-- Choose the target cutoff before the map is specified. -/
public theorem transport (K : ℝ) (u : 0 < ε) (v : Real.exp 10 ≤ A) :
    ∃ B : ℝ, A ≤ B ∧ ∀ {f : ℂ → ℂ} {S : Set ℂ} {a x : ℂ} {r d : ℝ},
      AnalyticOnNhd ℂ f univ → 0 < r → 0 < d →
      (∀ z ∈ S, dist z a ≤ K*d) → Growth.Crossing S (Growth.step * (ε*d)) a x →
      Control f a (ε*d) r A →
      (∀ z ∈ S, ∀ y ∈ closedBall z (ε*d), Test f y (ε*d) r A B) →
      Control f x (ε*d) r B := by
  obtain ⟨m,t⟩ := capacity K (mul_pos step_pos u)
  have e := large_one v
  refine ⟨inflate A (2*m+1),inflate_start e _,?_⟩
  intro f S a x r d l p q z h y w
  rw [← mul_assoc] at h
  apply Growth.propagate (P:=fun i t ↦ i ≤ 2*m+1 → Control f t (ε*d) r (inflate A i))
    t q z h (fun _ ↦ y) _ _ le_rfl
  · exact fun i _ G E ↦ (G (by omega)).raise p (inflate_base e i)
  intro i g s j _ Y F H
  rw [inflate]
  have b : i ≤ 2*m+1 := by omega
  exact advance l (mul_pos u q) p (v.trans (inflate_start e _)) (F b)
    (fun _ k ↦ (w g s _ k).adjust p (mul_pos u q) (inflate_start e _)
      (zero_le_one.trans (inflate_one e _)) (increasing e b))
    (by rw [dist_comm,← mul_assoc];exact Y)

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
