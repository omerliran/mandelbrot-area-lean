module

public import MandelbrotArea.SurgeryPeakTubeBefore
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
# A short ending interval, with a fully separated preimage and large derivative before it
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PeakTube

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

@[expose] public def finish (c : ℂ) (j k : ℕ) :=
  ‖deriv ((quad c)^[k]) (critical (j+1) c)‖

public structure Site (c : ℂ) (k : ℕ) (r A : ℝ) : Prop where
  clear : ∀ m < k, ∀ z, (quad c)^[m] z = 0 → A*r^2 < dist z c
  mark : ∃ y, (quad c)^[k] y = 0 ∧ A^2*dist y c < r^2 ∧
    InjOn ((quad c)^[k]) (ball c (A*dist y c))

public structure Turn (c : ℂ) (n j k : ℕ) (A : ℝ) : Prop where
  time : j+1+k = n
  pos : 0 < k
  large : A < ‖dyn c (j+1)‖
  norm : ∀ z ∈ zeros c n, A < ‖dyn c j‖^2*dist z c
  input : A*‖critical j c‖*finish c j k < 1
  output : A*‖critical n c‖*finish c j k < 1
  small : A*‖critical j c‖ < ‖critical n c‖
  initial : ∀ ℓ < k, A*‖critical j c‖ < ‖critical ℓ c‖
  last : ∀ ℓ : ℕ, j < ℓ → ℓ < n → A*‖critical j c‖ < ‖critical ℓ c‖
  site : Site c k ‖critical j c‖ A
  hits : ∀ R : ℝ, ‖critical j c‖ ≤ A*R →
    ∃ m < k, ∃ g v, Gap.ContactsAtScale.Hit c n m R g v

public structure Drop (c : ℂ) (n j k ℓ q : ℕ) (A : ℝ) : Prop where
  turn : Turn c n j k A
  below : k ≤ ℓ
  early : q*(ℓ+1) < j+1
  deep : A*‖critical ℓ c‖ < ‖critical j c‖

end PeakTube

end
end MandelbrotArea.Periods.Surgery
