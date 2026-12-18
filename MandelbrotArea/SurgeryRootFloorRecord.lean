module

public import MandelbrotArea.SurgeryRootFloorBound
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
# Bounded prefix derivative at a later running minimum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RootFloor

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

public theorem initial :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {n j k : ℕ} {B : ℝ},
      c ∉ attracting → 1 ≤ B → Low c B n → j+1+k = n →
      LastDisk.Clear c k ‖critical j c‖ → ‖dyn c (j+1)‖ ≤ A*B := by
  obtain ⟨A,a,F⟩ := RootFloor.bound
  refine ⟨A,a,?_⟩
  intro c n j k B s b l g h
  let x := critical (j+1) c
  obtain ⟨i,t,q⟩ := F s h (Gap.square_distance c j).le
  have p := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  have u := l i (by omega)
  rw [PeakTube.chain c g] at p u
  have v : 0 < ‖deriv ((quad c)^[k]) x‖ :=
    pos_of_mul_pos_left p (norm_nonneg _)
  apply le_of_mul_le_mul_left _ v
  apply u.trans
  unfold x
  linarith only [mul_le_mul_of_nonneg_left q (zero_le_one.trans b)]

public theorem close (s : c ∈ exceptional) (f : ¬Ample c) (b : 1 ≤ B) (p : 0 < δ) :
    ∀ᶠ j in atTop, δ ≤ Contacts.gain c j → ∀ k, Low c B (j+1+k) →
      ∃ i < k, ∃ z, (quad c)^[i] z = 0 ∧
        dist z c ≤ LastDisk.width*‖critical j c‖^2 := by
  obtain ⟨A,_,F⟩ := initial
  filter_upwards [LastDisk.divergence s f p (A*B)] with j h l k q
  by_contra! e
  exact (h l).not_ge
    (F s.2 b q rfl ⟨norm_pos_iff.mpr (LocalSize.no_zero s.2 j),e⟩)

end RootFloor

end
end MandelbrotArea.Periods.Surgery
