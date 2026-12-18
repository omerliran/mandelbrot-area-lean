module

public import MandelbrotArea.SurgeryLocalProductIsolation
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
# At a failed gain one witness has both low product and close return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LocalProduct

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

@[expose] public def Witness (c : ℂ) (n i j : ℕ) (A C : ℝ) :=
  i+j < n ∧
    (∀ y ∈ zeros c n, dist (critical i c) (critical n c) ≤ C*(dist y c * ‖dyn c n‖)) ∧
    ∀ y ∈ zeros c n, A * (‖critical j c‖^2*‖dyn c i‖) < dist y c * ‖dyn c n‖

public theorem obstruction (p : 0 < δ) (a : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∃ i j, Witness c n i j A C := by
  obtain ⟨K,k,t⟩ := Rescaling.forced_marked p
  obtain ⟨C,M,l,o,h⟩ := isolated (travelCost δ) k a
  refine ⟨C,l,?_⟩
  intro c B s u b
  filter_upwards [t s u b o] with n v
  intro g w
  obtain ⟨R,r,D,e,z,m,x⟩ := v g w
  have j : ¬ Test c n A C := fun P ↦ h s.2 P z m e x
  unfold Test at j
  push Not at j
  exact j

public theorem coverage (s : c ∈ exceptional) (p : 0 < δ) (a : 0 < A) (b : 0 < B)
    (h : ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧ Test c n A C) : Ample c := by
  by_contra f
  obtain ⟨C,l,H⟩ := obstruction p a
  obtain ⟨n,⟨t,g,k⟩,w⟩ := ((h C l).and_eventually (H s f b)).exists
  obtain ⟨i,j,v,x,y⟩ := w t g
  obtain ⟨z,q,m⟩ := k i j v x
  exact (y z q).not_ge m

end LocalProduct

end
end MandelbrotArea.Periods.Surgery
