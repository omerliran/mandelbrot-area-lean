module

public import MandelbrotArea.SurgeryFlightInteriorFinite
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
# Uniform continuity of a return between two comparable visits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightInterior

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
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open VariableDisk
open Gap.ContactsAtScale
open TerminalPacking
open QuadTransfer.Bands.Test.Flight
variable {a₀ b₁ β₀ d₀ : ℝ}
open FlightWindow
variable {u : ℕ}

public lemma scaled_slope (Ω : Source c k r R A B δ) (l : j ≤ k) (h : ‖critical j c‖ ≤ T*r) :
    R*‖dyn c (j+1)‖ ≤ 8*T^2*r^2 := by
  rw [critical_step]
  linarith only [mul_le_mul_of_nonneg_right (Ω.clear.slope l) (norm_nonneg (critical j c)),
    pow_le_pow_left₀ (norm_nonneg _) h 2]

public theorem continuity (t : 1 ≤ T) (a : 1 ≤ A) (d : 0 < θ) (p : 0 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {c x : ℂ} {k i j : ℕ} {r R B δ : ℝ},
      Source c k r R A B δ → i ≤ j → j < k →
      θ ≤ ‖dyn c (i+1)‖ → ‖critical j c‖ ≤ T*r →
      dist x (critical (i+1) c) < γ*r^2 →
      dist ((quad c)^[j-i] x) (critical (j+1) c) < α*r^2 := by
  let ν := min (1/16) (α/(32*T^2))
  have v : 0 < ν := by unfold ν; positivity
  have w : 16*ν ≤ 1 := by linarith only [show ν ≤ 1/16 from min_le_left _ _]
  have b : 32*ν*T^2 ≤ α := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 32*T^2)).mp
      (show ν ≤ α/(32*T^2) from min_le_right _ _)]
  let γ := ν*θ/(4*A)
  refine ⟨γ,by unfold γ; positivity,?_⟩
  intro c x k i j r R B δ Ω m l g h z
  have Y := Ω.clear.pos
  have Z : ball c (ν*R) ⊆ ball c R := ball_subset_ball
    (by linarith only [mul_le_mul_of_nonneg_right w Y.le,Y])
  have X : x ∈ ball ((quad c)^[i+1] c) (ν*R*‖deriv ((quad c)^[i+1]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state _ _ _).2.deriv]
    change _ < ν*R*‖dyn c (i+1)‖/4
    apply z.trans_le
    rw [← Ω.scale,show γ*(A*R) = ν*R*θ/4 by unfold γ; field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g (by positivity)) (by norm_num)
  obtain ⟨y,U,rfl⟩ := koebe_quarter' ((iterate_entire c _).mono (subset_univ _))
    ((Ω.injective (show i+1 ≤ k by omega)).mono Z) X
  have G := (physical_growth ((iterate_entire c _).mono (subset_univ _))
    (Ω.injective l) (z:=y) (by
      linarith only [mem_ball.mp U,mul_le_mul_of_nonneg_right w Y.le,Y])).1
  rw [← critical_eq,(state _ _ _).2.deriv] at G
  rw [← iterate_add_apply,show j-i+(i+1)=j+1 by omega]
  have J := scaled_slope Ω l.le h
  change dist ((quad c)^[j+1] y) _ ≤ 2*dist y c*‖dyn c (j+1)‖ at G
  linarith only [G,mul_le_mul_of_nonneg_right (mem_ball.mp U).le (norm_nonneg (dyn c (j+1))),
    mul_le_mul_of_nonneg_left J v.le,mul_le_mul_of_nonneg_right b (sq_nonneg r),
    mul_pos p (sq_pos_of_pos Ω.pos)]

end FlightInterior

end
end MandelbrotArea.Periods.Surgery
