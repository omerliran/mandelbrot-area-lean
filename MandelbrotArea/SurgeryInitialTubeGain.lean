module

public import MandelbrotArea.SurgeryInitialTubeIsolate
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
# Every late gain must follow a much smaller critical value arbitrarily early
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InitialTube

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
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured

public theorem quiet (s : c ∈ exceptional) (f : ¬Ample c)
    (N : ℕ) (p : 0 < δ) (a : 0 < A) (b : 1 ≤ B) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A →
      ∀ m : ℕ, n ≤ N*m → Initial c n m B → Contacts.gain c n < δ := by
  obtain ⟨K,t,G⟩ := forced_marked p
  obtain ⟨M,v,E⟩ := isolated (travelCost δ) N t A b
  filter_upwards [G s f a v] with n H
  intro y m l h
  by_contra! w
  obtain ⟨R,r,D,x,z,g,Q⟩ := H y w
  exact E s.2 l h y z g x Q

public theorem early (s : c ∈ exceptional) (f : ¬Ample c)
    (v : 0 < q) (p : 0 < δ) (a : 0 < A) (b : 1 ≤ B) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ Contacts.gain c n →
      ∃ j : ℕ, q*(j+1) ≤ n ∧ B*‖critical j c‖ < ‖critical n c‖ := by
  filter_upwards [quiet s f (2*q) p a b,eventually_ge_atTop q] with n H l
  intro y w
  have t : n ≤ 2*q*(n/q) := by
    have h : n < n/q*q+q := Nat.lt_div_mul_add v
    have x : q ≤ q*(n/q) := Nat.le_mul_of_pos_right _ (Nat.div_pos l v)
    rw [Nat.mul_comm q (n/q)] at x
    rw [Nat.mul_assoc,Nat.mul_comm q (n/q)]
    omega
  by_contra! e
  apply w.not_gt (H y _ t ?_)
  intro j u
  apply e
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right q (show j+1 ≤ n/q from u)).trans (Nat.div_mul_le_self n q)

public theorem coverage (s : c ∈ exceptional)
    (v : 0 < q) (p : 0 < δ) (a : 0 < A) (b : 1 ≤ B)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
      ∀ j : ℕ, q*(j+1) ≤ n → ‖critical n c‖ ≤ B*‖critical j c‖) :
    Ample c := by
  by_contra f
  obtain ⟨n,⟨y,w,z⟩,F⟩ := (h.and_eventually (early s f v p a b)).exists
  obtain ⟨j,u,l⟩ := F y w
  exact l.not_ge (z j u)

end InitialTube

end
end MandelbrotArea.Periods.Surgery
