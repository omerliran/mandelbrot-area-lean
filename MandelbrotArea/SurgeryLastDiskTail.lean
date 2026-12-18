module

public import MandelbrotArea.SurgeryLastDiskTransfer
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
# The final branch at a point of maximal logarithmic derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LastDisk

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

@[expose] public def size : ℝ := max (2*32^2) charge

public lemma size_large : 144 ≤ size :=
  le_trans (by norm_num : (144:ℝ) ≤ 2*32^2) (le_max_left _ _)

public lemma radius : 4*π < Rescaling.width size := by
  unfold Rescaling.width
  have J : 1 ≤ size := by linarith only [size_large]
  linarith only [Real.log_nonneg J,Real.pi_pos]

public lemma room (b : 1 ≤ B) (a : B ≤ size) :
    2*(Real.log B+π) < Rescaling.width size := by
  unfold Rescaling.width
  linarith only [Real.log_le_log (one_pos.trans_le b) a,Real.log_nonneg (b.trans a),Real.pi_pos]

public lemma tail (s : c ∉ attracting) (e : (quad c)^[n] w = 0)
    (W : Window c n w v U₀ (Rescaling.width size) (1/192))
    (g : j+1+k = n) (z : Rescaling.slope U₀ j = 1) :
    1 < 32*sqsize c w j*‖dyn c k‖^2 ∧
    InjOn ((quad c)^[k]) (ball c (2048*sqsize c w j)) := by
  have x := W.tail_branch e (by omega : j < n) z (by norm_num) (le_refl (32:ℝ))
    radius (room (by norm_num) (le_max_left _ _)) g
  have y := x.gain (no_short_of_out s n)
  refine ⟨by linarith only [y],?_⟩
  rw [show (2048:ℝ)*sqsize c w j = 32*(2*32*sqsize c w j) by ring]
  exact x.univalent

end LastDisk

end
end MandelbrotArea.Periods.Surgery
