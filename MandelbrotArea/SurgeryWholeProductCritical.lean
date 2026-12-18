module

public import MandelbrotArea.SurgeryAdaptiveProductGain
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
# A critical-orbit product test without precritical data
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

public theorem critical_obstruction (s : c ∈ exceptional) (u : ¬Ample c)
    (p : 0 < δ) (a : 0 < A) (b : 0 < B) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∃ i j, i+j < n ∧ ∀ l ≤ n,
        A * (‖critical j c‖^2*‖dyn c i‖) < ‖critical l c‖^2 * ‖dyn c n‖ := by
  have v := one_pos.trans_le Span.scale_one
  filter_upwards [obstruction s u p (mul_pos v a) b] with n f
  intro d g
  obtain ⟨i,j,t,h⟩ := f d g
  refine ⟨i,j,t,?_⟩
  intro l k
  obtain ⟨y,⟨q,r,e⟩,z⟩ := Span.first_root s.2 l
  apply lt_of_mul_lt_mul_left _ v.le
  linarith only [h y ⟨q,r.trans k,e⟩,mul_le_mul_of_nonneg_right z (norm_nonneg (dyn c n))]

public theorem critical_coverage (s : c ∈ exceptional)
    (p : 0 < δ) (a : 0 < A) (b : 0 < B)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
      ∀ i j, i+j < n → ∃ l ≤ n,
        ‖critical l c‖^2 * ‖dyn c n‖ ≤ A * (‖critical j c‖^2*‖dyn c i‖)) :
    Ample c := by
  by_contra f
  obtain ⟨n,⟨t,g,k⟩,w⟩ := (h.and_eventually (critical_obstruction s f p a b)).exists
  obtain ⟨i,j,l,y⟩ := w t g
  obtain ⟨z,v,m⟩ := k i j l
  exact (y z v).not_ge m

end WholeProduct

end
end MandelbrotArea.Periods.Surgery
