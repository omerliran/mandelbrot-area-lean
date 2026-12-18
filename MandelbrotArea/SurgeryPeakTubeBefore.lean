module

public import MandelbrotArea.SurgeryPeakTubeClear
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
# A much smaller critical value beyond the short terminal length and still arbitrarily early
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

public theorem before (N : ℕ) (t : 1 ≤ T) (p : 0 < η) (v : η ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c w : ℂ} {n i j k m : ℕ} {d B K H L : ℝ},
      c ∉ attracting → Stop c w n i j k d B K H T η L →
      j ≤ N*m → C*‖(quad c)^[j] w‖ < ‖critical j c‖ →
        ∃ ℓ < m, ‖critical ℓ c‖ < C*‖(quad c)^[j] w‖ := by
  obtain ⟨C,o,F⟩ := ShortLift.control ((one_le_div p).mpr (v.trans t)) N
  refine ⟨C,o,?_⟩
  intro c w n i j k m d B K H L s h a z
  have P := h.pos
  have V := h.path.right
  have W := h.pair.step.stop
  have t₀ := PhaseTube.free P p V W
  have M : ShortLift.Free c w j (η*d) := fun _ l y Y ↦ V.2 y ⟨_,l.trans_lt W,Y⟩
  have g : dist c w ≤ (T/η)*(η*d) := by
    rw [dist_comm,← mul_assoc,div_mul_cancel₀ _ p.ne']
    exact V.1
  by_contra! e
  have X := (F s (norm_pos_iff.mpr t₀) (mul_pos p P) g M a e le_rfl).1
  rw [← critical_eq] at X
  exact z.not_ge X

public theorem short (q : ℕ) (t : 1 ≤ T) (p : 0 < η) (v : η ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c w : ℂ} {n i j k : ℕ} {d B K H L : ℝ},
      c ∉ attracting → Stop c w n i j k d B K H T η L →
      Rescaling.price H (scaleCost*1^2) ≤ 2*B^2 →
      C*‖(quad c)^[j] w‖ < ‖critical j c‖ →
      ∃ ℓ, k ≤ ℓ ∧ q*(ℓ+1) < j+1 ∧ ‖critical ℓ c‖ < C*‖(quad c)^[j] w‖ := by
  obtain ⟨C,o,F⟩ := before (2*(q+1)) t p v
  refine ⟨C,o,?_⟩
  intro c w n i j k d B K H L s h z a
  have P (ℓ) (e : ‖critical ℓ c‖ < C*‖(quad c)^[j] w‖) : k ≤ ℓ := by
    by_contra! r
    have R := h.earlier s (le_refl 1) z r
    linarith only [R,e,a]
  have J : j ≤ 2*(q+1)*(j/(q+1)+1) := by
    have R : j+1 ≤ (q+1)*(j/(q+1)+1) := WideFlat.window_length _ (Nat.succ_pos _)
    rw [Nat.mul_assoc];omega
  have G : q+1 ≤ j := by
    obtain ⟨ℓ,l,r⟩ := F s h J a
    have e := h.pair.pos.trans_le (P _ r)
    have V : 1 ≤ j/(q+1) := by omega
    simpa only [one_mul] using (Nat.le_div_iff_mul_le (Nat.succ_pos q)).mp V
  have V : j ≤ 2*(q+1)*(j/(q+1)) := by
    have h : j < j/(q+1)*(q+1)+(q+1) := Nat.lt_div_mul_add (Nat.succ_pos _)
    have l : q+1 ≤ (q+1)*(j/(q+1)) := Nat.le_mul_of_pos_right _ (Nat.div_pos G (Nat.succ_pos _))
    rw [Nat.mul_comm (q+1) (j/(q+1))] at l
    rw [Nat.mul_assoc,Nat.mul_comm (q+1) (j/(q+1))]
    omega
  obtain ⟨ℓ,l,r⟩ := F s h V a
  refine ⟨ℓ,P _ r,Nat.lt_succ_of_le ?_,r⟩
  apply le_trans _ (Nat.div_mul_le_self j (q+1))
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul l (Nat.le_succ _)

end PeakTube

end
end MandelbrotArea.Periods.Surgery
