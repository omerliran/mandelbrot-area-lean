module

public import MandelbrotArea.SurgeryPrefixPackingGain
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
# A coverage criterion at a protected split of the critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PrefixPacking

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
open Gap.PhaseTube

public lemma product (s : c ∉ attracting) (h : ¬Flat c i j A) :
    ∃ l ≤ j, A * ‖dyn c (i+1)‖ * ‖dyn c l‖ < ‖dyn c (i+1+j)‖ := by
  unfold Flat at h
  push Not at h
  obtain ⟨l,m,v⟩ := h
  refine ⟨l,m,?_⟩
  rw [add_comm (i+1),dyn_add c (i+1) j,norm_mul,mul_right_comm A]
  have p := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
  exact mul_lt_mul_of_pos_right v p

public theorem obstruction (s : c ∉ attracting) (u : ¬Ample c)
    (p : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ A) :
    ∀ᶠ m in atTop, δ ≤ Contacts.gain c m → ∀ i j, i+1+j = m →
      Protected c i j B →
      ∃ l ≤ j, A * ‖dyn c (i+1)‖ * ‖dyn c l‖ < ‖dyn c m‖ := by
  filter_upwards [fast s u p b t] with m y
  rintro g i j rfl h
  exact product s (y g i j rfl h)

public theorem coverage (s : c ∉ attracting)
    (p : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ A)
    (h : ∃ᶠ m in atTop, δ ≤ Contacts.gain c m ∧ ∃ i j, i+1+j = m ∧ Protected c i j B ∧
      ∀ l ≤ j, ‖dyn c m‖ ≤ A * ‖dyn c (i+1)‖ * ‖dyn c l‖) : Ample c := by
  by_contra f
  obtain ⟨m,⟨v,i,j,e,g,k⟩,z⟩ := (h.and_eventually (obstruction s f p b t)).exists
  obtain ⟨l,y,w⟩ := z v i j e g
  exact w.not_ge (k l y)

end PrefixPacking

end
end MandelbrotArea.Periods.Surgery
