module

public import MandelbrotArea.SurgeryPeakTubeData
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
# Simultaneous inverse contacts and an isolated root at the complementary time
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

public lemma decrease (a : A ≤ B) (x : B*‖z‖*finish c j k < 1) :
    A*‖z‖*finish c j k < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (norm_nonneg _))
    (show 0 ≤ finish c j k from norm_nonneg _)) x

public lemma Stop.site (h : Stop c w n i j k d B K H T η L) (s : c ∈ exceptional)
    (a : 1 ≤ A) (b : Rescaling.price H A ≤ 2*B^2) (l : 32*A^2 ≤ B^2)
    (p : 4096*‖critical j c‖*finish c j k < 1)
    (t : 4096*‖critical n c‖*finish c j k < 1) : Site c k ‖critical j c‖ A := by
  obtain ⟨g,o⟩ := terminal_zero h.pair.root h.pair.index
  refine ⟨fun _ v _ e ↦ h.root a b v e,_,g,?_,?_⟩
  · rw [o]
    linarith only [separate s h.pair p t,mul_le_mul_of_nonneg_right l h.pair.radius_pos.le]
  apply h.pair.tail.univalent.mono (ball_subset_ball ?_)
  rw [o]
  linarith only [mul_le_mul_of_nonneg_right l h.pair.radius_pos.le,
    mul_le_mul_of_nonneg_right (le_self_pow₀ a (by decide : 2 ≠ 0)) h.pair.radius_pos.le,
    mul_pos (one_pos.trans_le a) h.pair.radius_pos]

public theorem hits (s : c ∈ exceptional) (h : Rescaling.Two c w n B i j k)
    (a : 1 ≤ A)
    (p : (4096*A)*‖critical j c‖*finish c j k < 1)
    (t : (4096*A)*‖critical n c‖*finish c j k < 1)
    (u : ‖critical j c‖ ≤ A*R) :
    ∃ m < k, ∃ g v, Gap.ContactsAtScale.Hit c n m R g v := by
  have y := norm_pos_iff.mpr (LocalSize.no_zero s.2 j)
  have x := one_pos.trans_le a
  have q : 0 < R := pos_of_mul_pos_right (y.trans_le u) x.le
  have d : 4096 ≤ 4096*A := by linarith only [a]
  apply hit s h (decrease d p) (decrease d t) _ q
  apply le_of_mul_le_mul_left _ x
  change A * (128*‖critical j c‖^2*finish c j k) ≤ A*R
  linarith only [mul_lt_mul_of_pos_right p y,u,y]

public theorem small (s : c ∈ exceptional) (h : Rescaling.Two c w n B i j k)
    (p : 4096*‖critical j c‖*finish c j k < 1)
    (t : 4096*‖critical n c‖*finish c j k < 1)
    (e : ∀ m < k, (A+1)*‖critical j c‖ < ‖critical m c‖) :
    A*‖critical j c‖ < ‖critical n c‖ := by
  obtain ⟨m,l,_,_,F⟩ := hits s h (le_refl 1) (by simpa only [mul_one] using p)
    (by simpa only [mul_one] using t) (R:=‖critical j c‖) (by rw [one_mul])
  have V := dist_triangle (critical m c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at V
  linarith only [V,F.interior,e _ l]

end PeakTube

end
end MandelbrotArea.Periods.Surgery
