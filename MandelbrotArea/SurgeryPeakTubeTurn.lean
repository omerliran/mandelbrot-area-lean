module

public import MandelbrotArea.SurgeryPeakTubeReach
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
# Data at the large derivative before a short terminal inverse obstruction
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

public theorem turn (a : 1 ≤ A) (z : 1 ≤ K) (H M : ℝ) :
    ∃ Y : ℝ, ∀ᶠ B in atTop, ∀ {c w : ℂ} {n i j k : ℕ} {d T η L : ℝ},
      c ∈ exceptional → ‖dyn c (n+1)‖ ≤ M → Stop c w n i j k d B K H T η L →
      Y < ‖dyn c j‖^2*d → Turn c n j k A := by
  obtain ⟨C,_,F⟩ := after a
  have o : 1 ≤ A+1 := by linarith only [a]
  let Y := max (A*K) (max (K*scaleCost*A^2) (K*scaleCost*(4096*A*M)^2))
  have y₀ : A*K ≤ Y := le_max_left _ _
  have y₁ : K*scaleCost*A^2 ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have y₂ : K*scaleCost*(4096*A*M)^2 ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Y,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Rescaling.price H A),
    eventually_ge_atTop (Rescaling.price H C),eventually_ge_atTop (32*A^2),
    eventually_ge_atTop (Rescaling.price H (scaleCost*(A+1)^2))] with B b b₀ b₁ b₂ b₃
  intro c w n i j k d T η L s U h t
  have u := one_pos.trans_le z
  have v := one_pos.trans_le a
  have x := le_self_pow₀ b (by decide : 2 ≠ 0)
  have X : B ≤ 2*B^2 := by linarith only [x,b]
  have W : K*scaleCost*(4096*A*‖dyn c (n+1)‖)^2 < ‖dyn c j‖^2*d :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left U (by positivity)) 2)
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le z Span.scale_one))) (y₂.trans_lt t)
  obtain ⟨P,Q⟩ := h.contracts s.2 z W
  have e : 4096 ≤ 4096*A := by linarith only [a]
  have p := decrease e (show (4096*A)*‖critical j c‖*finish c j k < 1 from P)
  have q := decrease e (show (4096*A)*‖critical n c‖*finish c j k < 1 from Q)
  have Z (m) (l : m < k) := h.earlier s.2 o (b₃.trans X) l
  have f : A ≤ 4096*A := by linarith only [a]
  refine ⟨h.pair.index,h.pair.pos,h.expands s.2 z (y₁.trans_lt t),?_,
    decrease f P,decrease f Q,small s h.pair p q Z,?_,fun _ l r ↦ F s.2 h (b₁.trans X) l r,
    h.site s a (b₀.trans X) (b₂.trans x) p q,fun _ l ↦ hits s h.pair a P Q l⟩
  · intro z l
    apply lt_of_mul_lt_mul_right _ u.le
    linarith only [y₀,t,mul_le_mul_of_nonneg_left (h.safe z l) (sq_nonneg ‖dyn c j‖)]
  intro m l
  linarith only [Z m l,norm_nonneg (critical j c)]

end PeakTube

end
end MandelbrotArea.Periods.Surgery
