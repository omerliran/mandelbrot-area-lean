module

public import MandelbrotArea.SurgeryWideFlatMass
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
# An arbitrarily short second product or repeated motion on every omitted disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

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

public theorem scaled (p : 0 < δ) (a : 0 < A) (e : 0 < ε) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {D : ℝ}, c ∈ exceptional → ¬Ample c → 0 < D →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ShortLift.Short c n q A C ∨
          ∀ R : ℝ, (∃ z ∈ zeros c n, 1000000000*(C*(dist z c*‖dyn c n‖)) ≤ R) →
          Start c (critical n c) (n/q+1) R → Return c (critical n c) (n/q+1) R ε := by
  obtain ⟨M₀,h⟩ := packed e
  have H : Packed (M₀+1) ε := by
    intro c y R D I m x z L U b d j
    exact (h x z L U b d j).trans (Nat.le_succ _)
  have r : 0 < 2*tariff q (M₀+1)*A := by unfold tariff; positivity
  obtain ⟨C,t,F⟩ := MassLift.necessary p r u
  refine ⟨C,t,?_⟩
  intro c D s f d
  filter_upwards [F s f d] with n G
  intro j g
  by_cases b : ShortLift.Short c n q A C
  · exact Or.inl b
  refine Or.inr ?_
  rintro R ⟨y,v,o⟩ w
  by_contra U
  obtain ⟨z,z₀,z₁,z₂⟩ := ProductFlat.nearest s.2 n
  have x := norm_pos_iff.mpr (no_short_of_out s.2 n).nonzero
  have k : C*(dist z c*‖dyn c n‖) ≤ R/1000000000 := by
    linarith only [o,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (z₂ y v) x.le) (zero_le_one.trans t)]
  have l : 0 < R := by
    linarith only [k,mul_pos (one_pos.trans_le t) (mul_pos z₁ x)]
  obtain ⟨i,a',w'⟩ := G j g
  obtain ⟨m,r',d',e'⟩ := H.pair s.2 l w U k (Nat.lt_mul_div_succ n u).le
    (mul_pos z₁ x) a (w' _ z₀)
  exact b ⟨m,r',fun y l ↦ d'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (z₂ y l) x.le) (zero_le_one.trans t)),i,a',fun y l ↦
    e'.trans_le (mul_le_mul_of_nonneg_right (z₂ y l) x.le)⟩

end WideFlat

end
end MandelbrotArea.Periods.Surgery
