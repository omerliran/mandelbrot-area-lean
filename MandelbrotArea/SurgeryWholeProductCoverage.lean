module

public import MandelbrotArea.SurgeryWholeProductIsolation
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
# A product obstruction at every large isolated gain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WholeProduct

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

public theorem obstruction (s : c ∈ exceptional) (u : ¬Ample c)
    (p : 0 < δ) (a : 0 < A) (b : 0 < B) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∃ i j, i+j < n ∧ ∀ y ∈ zeros c n,
        A * (‖critical j c‖^2*‖dyn c i‖) < dist y c * ‖dyn c n‖ := by
  obtain ⟨K,k,t⟩ := Rescaling.forced_marked p
  obtain ⟨M,o,h⟩ := isolated (travelCost δ) k a
  filter_upwards [t s u b o] with n v
  intro l w
  obtain ⟨R,r,D,e,z,m,x⟩ := v l w
  have j : ¬ Test c n A := fun P ↦ h s.2 P z m e x
  unfold Test at j
  push Not at j
  exact j

public theorem coverage (s : c ∈ exceptional) (p : 0 < δ) (a : 0 < A) (b : 0 < B)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧ Test c n A) :
    Ample c := by
  by_contra f
  obtain ⟨n,⟨t,g,k⟩,w⟩ := (h.and_eventually (obstruction s f p a b)).exists
  obtain ⟨i,j,l,y⟩ := w t g
  obtain ⟨z,v,m⟩ := k i j l
  exact (y z v).not_ge m

end WholeProduct

end
end MandelbrotArea.Periods.Surgery
