module

public import MandelbrotArea.SurgeryGainLagShrink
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
# Propagation from a small interior disk to a contact at unit relative distance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace GainLag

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
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open LastDisk
open Margins

public theorem propagate (p : 0 < δ) (v : 0 < τ) (q : τ < 1) (e : 0 < ε) (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℂ → ℂ} {c a : ℂ} {d : ℝ},
      0 < d → dist a c = d → AnalyticOnNhd ℂ f (closedBall c ((1+δ)*d)) →
      (∀ z ∈ sphere c ((1+δ)*d), ‖f z‖ ≤ B) →
      (∀ z ∈ closedBall c (τ*d), ‖f z‖ < η) → ‖f a‖ < ε := by
  obtain ⟨n,u⟩ := pow_unbounded_of_one_lt (B/(ε/2)) (show 1 < 1+δ by linarith only [p])
  refine ⟨ε/2*τ^n,by positivity,?_⟩
  intro f c a d h t g J k
  have X := OneBranch.annulus (B:=ε/2/d^n) (mul_pos v h)
    (mul_lt_of_lt_one_left h q) (lt_mul_of_one_lt_left h (by linarith only [p]))
    t g n
  have Y (z) (s : z ∈ sphere c (τ*d)) : ‖f z‖ ≤ ε/2/d^n*(τ*d)^n := by
    apply (k _ (sphere_subset_closedBall s)).le.trans
    rw [mul_pow]
    exact le_of_eq (by field_simp)
  have Z (z) (s : z ∈ sphere c ((1+δ)*d)) :
      ‖f z‖ ≤ ε/2/d^n*((1+δ)*d)^n := by
    apply (J z s).trans
    apply ((div_lt_iff₀' (half_pos e)).mp u).le.trans
    rw [mul_pow]
    exact le_of_eq (by field_simp)
  have R := X Y Z
  rw [div_mul_cancel₀ _ (by positivity)] at R
  exact R.trans_lt (half_lt_self e)

end GainLag

end
end MandelbrotArea.Periods.Surgery
