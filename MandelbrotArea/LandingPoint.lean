module

public import MandelbrotArea.LandingCrowding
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
# A single postcritical point with large forward derivatives and small gaps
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

open Renorm.Envelope
variable {U V : Set ℂ}

/-- Only points with these explicit forward bounds need to be checked. -/
@[expose] public def Candidate (c x : ℂ) : Prop :=
  x ∈ orbitSet c ∧ 0 < dist x c ∧ dist x c ≤ 1/4 ∧ 1 ≤ 2*‖x‖ ∧
  ∀ n, 1 ≤ ‖mulAt c x n‖

public lemma Flat.candidate (a : Flat c) : Candidate c (a.mark 1) := by
  obtain ⟨p,v⟩ := a.peak_location
  have t : dist (a.mark 1) c = ‖a.mark 0‖^2 := by
    rw [dist_eq_norm,← zero_add (1:ℤ),a.moves,quad,add_sub_cancel_right,norm_pow]
  have y := a.positive_of 0 (a.positive 0)
  exact ⟨a.post _,by rw [t]; positivity,by rw [t];nlinarith,v,fun n ↦ (a.two_sides n).2⟩

public theorem exceptional_point (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B) :
    ∃ x, Candidate c x ∧ ∀ (p : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {q U V R}, Level c q U V → Multiples c q R →
        R < δ → Crowded c q U x (ε*R^p) := by
  obtain ⟨a⟩ := flat s d
  refine ⟨_,a.candidate,fun p ε e ↦ ?_⟩
  simpa only [zero_add] using a.rapid s 0 p e

public theorem of_clearance (s : InfiniteReturns c)
    (h : ∀ x, Candidate c x → ∃ (p : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → ∃ q U V R, Level c q U V ∧ Multiples c q R ∧ R < δ ∧
        ¬ Crowded c q U x (ε*R^p)) : ∃ A, 0 < A ∧ Supply c A := by
  by_contra d
  obtain ⟨x,a,b⟩ := exceptional_point s d
  obtain ⟨p,ε,t,w⟩ := h x a
  obtain ⟨δ,f,e⟩ := b p ε t
  obtain ⟨_,_,_,_,u,v,r,y⟩ := w δ f
  exact y (e u v r)

end Landing

end
end MandelbrotArea.Periods.Ramified
