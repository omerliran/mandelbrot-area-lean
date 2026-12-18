module

public import MandelbrotArea.SurgeryGainLagUniform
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
# Arbitrarily small distance to the center at every sufficiently late fixed gain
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

public lemma margin (s : c ∉ attracting) (g : δ ≤ Contacts.gain c n) :
    (1+δ)*proximity c n ≤ proximity c (n-1) := by
  rw [Contacts.gain,le_sub_iff_add_le,le_div_iff₀ (proximity_pos s n),add_comm δ] at g
  exact g

public theorem shrink (s : c ∉ attracting) (p : 0 < δ) (e : 0 < ε) :
    ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → proximity c n < ε := by
  have h : BddBelow (range (proximity c)) := ⟨0,by
    rintro _ ⟨m,rfl⟩
    exact (proximity_pos s m).le⟩
  obtain ⟨i,t⟩ := exists_lt_of_ciInf_lt (f:=proximity c)
    (show (⨅ n, proximity c n) < (⨅ n, proximity c n)+δ*ε from
      lt_add_of_pos_right _ (mul_pos p e))
  filter_upwards [eventually_gt_atTop i] with n l g
  have k := proximity_mono c (by omega : i ≤ n-1)
  by_contra! r
  linarith only [t,k,ciInf_le h n,margin s g,mul_le_mul_of_nonneg_left r p.le]

end GainLag

end
end MandelbrotArea.Periods.Surgery
