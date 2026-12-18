module

public import MandelbrotArea.SurgeryPeakTubeHit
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
# Root exclusion at the larger displacement and a gap before the reflected time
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

public lemma Stop.root (h : Stop c w n i j k d B K H T η L)
    (a : 1 ≤ A) (b : Rescaling.price H A ≤ 2*B^2)
    (r : m < k) (e : (quad c)^[m] z = 0) :
    A*‖critical j c‖^2 < dist z c := by
  have l : j+1+m < n := by have := h.pair.index; omega
  have F := h.pair.step.last m l z e
  have Q := h.carry.farther a l e
    ((mul_le_mul_of_nonneg_right b h.pair.radius_pos.le).trans_lt F)
  rwa [sqsize,← critical_eq] at Q

public theorem Stop.earlier (h : Stop c w n i j k d B K H T η L)
    (s : c ∉ attracting) (a : 1 ≤ A)
    (b : Rescaling.price H (scaleCost*A^2) ≤ 2*B^2) (r : m < k) :
    A*‖critical j c‖ < ‖critical m c‖ := by
  obtain ⟨x,⟨t,u,y⟩,f⟩ := Span.first_root s m
  have v := one_le_mul_of_one_le_of_one_le Span.scale_one (one_le_pow₀ a (n:=2))
  have H := h.root v b (u.trans_lt r) y
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  apply lt_of_mul_lt_mul_left _ (zero_le_one.trans Span.scale_one)
  linarith only [H,f]

public theorem after (a : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c w : ℂ} {n i j k ℓ : ℕ} {d B K H T η L : ℝ},
      c ∉ attracting → Stop c w n i j k d B K H T η L →
      Rescaling.price H C ≤ 2*B^2 → j < ℓ → ℓ < n →
        A*‖critical j c‖ < ‖critical ℓ c‖ := by
  obtain ⟨M,v,F⟩ := ShortLift.control (le_refl (1:ℝ)) 1
  have t := one_le_mul_of_one_le_of_one_le v a
  have u := one_le_mul_of_one_le_of_one_le Span.scale_one (one_le_pow₀ t (n:=2))
  refine ⟨max 2 (scaleCost*(M*A)^2),u.trans (le_max_right _ _),?_⟩
  intro c w n i j k ℓ d B K H T η L s h z l r
  let C := max 2 (scaleCost*(M*A)^2)
  have o : 2 ≤ C := le_max_left _ _
  have b : 1 ≤ C := by linarith only [o]
  let p := ℓ-(j+1)
  have e : j+1+p = ℓ := Nat.add_sub_of_le l
  have y : p < k := by have := h.pair.index;omega
  have Y (q) (q₀ : q < k) : M*A*‖critical j c‖ < ‖critical q c‖ := by
    obtain ⟨x,⟨g,f,E⟩,P⟩ := Span.first_root s q
    have R := h.root b z (f.trans_lt q₀) E
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans Span.scale_one)
    linarith only [R,P,mul_le_mul_of_nonneg_right (show scaleCost*(M*A)^2 ≤ C from le_max_right _ _)
      (sq_nonneg ‖critical j c‖)]
  have V : ShortLift.Free c (critical (j+1) c) p (‖critical j c‖^2) := by
    intro m t x e
    have E := dist_triangle x (critical (j+1) c) c
    rw [square_distance,dist_comm x (critical (j+1) c)] at E
    linarith only [E,h.root b z (t.trans_lt y) e,
      mul_le_mul_of_nonneg_right o (sq_nonneg ‖critical j c‖)]
  have J := norm_pos_iff.mpr (LocalSize.no_zero s j)
  by_contra! D
  have W : (quad c)^[p] (critical (j+1) c) = critical ℓ c := terminal_value e
  have X := F s (mul_pos (one_pos.trans_le a) J) (sq_pos_of_pos J)
    (show dist c (critical (j+1) c) ≤ 1*‖critical j c‖^2 by rw [dist_comm,square_distance,one_mul])
    V (m:=k) (by omega) (fun q q₀ ↦ by rw [← mul_assoc];exact (Y _ q₀).le) (by rw [W];exact D)
  have E := X.1
  rw [← critical_eq,← mul_assoc] at E
  exact (Y _ y).not_ge E

end PeakTube

end
end MandelbrotArea.Periods.Surgery
