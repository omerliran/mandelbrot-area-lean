module

public import MandelbrotArea.SurgeryEarlySplitMatched
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Normalization at a weak return near the terminal orbit point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace EarlySplit

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open WideFlat Gap.ContactsAtScale

public lemma anchor (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ) (a : 0 < A)
    (e : 0 < ε) (w : 0 < θ) (v : 0 < q) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ Contacts.gain c n →
      ∀ m : ℕ, n+1 ≤ q*(m+1) → ∃ i : ℕ, 2*i < n ∧
        dist (critical i c) (critical n c) < ε*‖critical n c‖ ∧
        ‖dyn c (i+1)‖ ≤ ε*‖dyn c (n+1)‖ ∧
        ((i:ℝ)+1)^3*‖dyn c (i+1)‖ ≤ θ*((↑(min i m):ℝ)+1)^3 := by
  let K := max (A*(q:ℝ)^3/θ) (1/ε)
  have k : 0 < K := by unfold K; positivity
  have h : 1 ≤ K*ε := (div_le_iff₀ e).mp (le_max_right _ _)
  have l : A*(q:ℝ)^3 ≤ K*θ := (div_le_iff₀ w).mp (le_max_left _ _)
  filter_upwards [ResidualProduct.timing s u p a k (le_refl (2:ℝ)) e 1 Nat.one_pos] with n H
  intro b y m t
  obtain ⟨i,j,_,L,_,_,_,d,c₀,_⟩ := H b y
  refine ⟨i,by omega,d,le_of_mul_le_mul_left ?_ k,?_⟩
  · linarith only [c₀,mul_le_mul_of_nonneg_right h (norm_nonneg (dyn c (n+1)))]
  have l' : (q:ℝ)^3*‖dyn c (i+1)‖ ≤ θ := by
    apply le_of_mul_le_mul_left _ k
    linarith only [l,mul_le_mul_of_nonneg_right (c₀.le.trans b) (show 0 ≤ (q:ℝ)^3 by positivity)]
  have r : (i:ℝ)+1 ≤ (q:ℝ)*((↑(min i m):ℝ)+1) := by
    have R : i+1 ≤ q*(min i m+1) := by
      rcases le_total i m with o|o
      · rw [min_eq_left o]
        exact Nat.le_mul_of_pos_left _ v
      rw [min_eq_right o]
      exact (by omega : i+1 ≤ n+1).trans t
    exact_mod_cast R
  have X := pow_le_pow_left₀ (by positivity) r 3
  rw [mul_pow] at X
  linarith only [mul_le_mul_of_nonneg_right X (norm_nonneg (dyn c (i+1))),
    mul_le_mul_of_nonneg_right l' (show 0 ≤ ((↑(min i m):ℝ)+1)^3 by positivity)]

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
