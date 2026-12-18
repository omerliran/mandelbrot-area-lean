module

public import MandelbrotArea.SurgeryFiniteSheetLower
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Uniform estimates for a holomorphic square root with a finite number of sign hits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FiniteSheet

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Contacts Rigidity


public structure Signs (f : ℂ → ℂ) (c : ℂ) (R D : ℝ) (q : ℕ) : Prop where
  ana : AnalyticOnNhd ℂ f (ball c R)
  hits : ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ z ∈ ball c R, (f z)^2 = 1 → z ∈ I
  free : ∀ z ∈ ball c (2*D), (f z)^2 ≠ 1

namespace Signs
variable (U₀ : Signs f c R D q)
include U₀

public lemma neg : Signs (-f) c R D q := by
  obtain ⟨I,j,t⟩ := U₀.hits
  exact ⟨U₀.ana.neg,⟨I,j,by simpa using t⟩,by simpa using U₀.free⟩

public lemma affine (p : 2*D ≤ R) :
    FewHits (fun z ↦ (1+f z)/2) c R q ∧ Omits (fun z ↦ (1+f z)/2) c (2*D) := by
  let g := fun z ↦ (1+f z)/2
  have v : AnalyticOnNhd ℂ g (ball c R) :=
    fun x l ↦ (analyticAt_const.add (U₀.ana _ l)).div_const
  have e (x) (h : g x = 0 ∨ g x = 1) : (f x)^2 = 1 := by
    rcases h with t|t
    · have z : f x = -1 := eq_neg_of_add_eq_zero_right
        ((div_eq_zero_iff.mp t).resolve_right two_ne_zero)
      rw [z,neg_sq,one_pow]
    have w := (div_eq_one_iff_eq two_ne_zero).mp t
    have z : f x = 1 := add_left_cancel (w.trans (one_add_one_eq_two (R:=ℂ)).symm)
    rw [z,one_pow]
  obtain ⟨I,j,t⟩ := U₀.hits
  exact ⟨⟨v,I,j,fun _ l s ↦ t _ l (e _ s)⟩,v.mono (ball_subset_ball p),
    fun _ l h ↦ U₀.free _ l (e _ (.inl h)),fun _ l h ↦ U₀.free _ l (e _ (.inr h))⟩

end Signs

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
