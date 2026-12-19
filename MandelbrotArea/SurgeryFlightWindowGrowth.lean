module

public import MandelbrotArea.SurgeryFlightWindowSource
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
# Uniform motion estimates over the source disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FlightWindow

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

namespace Source
variable (Ω : Source c k r R A B δ)
include Ω

public lemma room (m : x ∈ ball c (R/128)) : ball x (R/2) ⊆ ball c R := by
  intro y t
  rw [mem_ball]
  linarith only [mem_ball.mp t,mem_ball.mp m,dist_triangle y x c,Ω.clear.pos]

public lemma growth (l : i ≤ k) (m : x ∈ ball c (R/128))
    (t : z ∈ ball c (R/128)) :
    dist ((quad c)^[i] z) ((quad c)^[i] x) ≤ 4*dist z x*‖dyn c i‖ := by
  have W := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    ((Ω.injective l).mono (Ω.room m)) (z:=z)
    (by linarith only [mem_ball.mp t,mem_ball.mp m,dist_triangle_right z x c,Ω.clear.pos])).1
  linarith only [W,mul_le_mul_of_nonneg_left (Ω.deriv l m).1 (dist_nonneg (x:=z) (y:=x))]

public lemma motion (l : i ≤ k) (f : ‖critical i c‖ ≤ 4*r)
    (m : x ∈ ball c (R/128)) (t : z ∈ ball c (R/128))
    (p : 0 ≤ ε) (q : dist z x ≤ ε*R) :
    dist ((quad c)^[i] z) ((quad c)^[i] x) ≤ 64*ε*r := by
  have W : R*‖dyn c i‖ ≤ 16*r := by linarith only [f,Ω.clear.slope l]
  linarith only [Ω.growth l m t,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c i)),
    mul_le_mul_of_nonneg_left W p]

public lemma weak (l : i ≤ k) (e : ‖dyn c (i+1)‖ ≤ ε) (m : x ∈ ball c (R/128)) :
    dist ((quad c)^[i] x) (critical i c) ≤ ε*r := by
  have G := (physical_growth ((iterate_entire c i).mono (subset_univ _)) (Ω.injective l)
    (z:=x) (by linarith only [mem_ball.mp m,Ω.clear.pos])).1
  rw [← critical_eq,(state c c i).2.deriv] at G
  change _ ≤ 2*dist x c*‖dyn c i‖ at G
  have V := Ω.earlier i l
  rw [critical_step] at e
  have W : R*‖dyn c i‖ ≤ ε*r := by
    apply le_of_mul_le_mul_left _ Ω.pos
    have w : R*r*‖dyn c i‖ ≤ R*(A*‖critical i c‖)*‖dyn c i‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left V Ω.clear.pos.le) (norm_nonneg _)
    have u := congrArg (fun y : ℝ ↦ y*‖critical i c‖*‖dyn c i‖) Ω.scale
    linarith only [u,w,mul_le_mul_of_nonneg_right e (sq_nonneg r),
      show 0 ≤ R*r*‖dyn c i‖ by have := Ω.pos; have := Ω.clear.pos; positivity]
  linarith only [G,W,mul_le_mul_of_nonneg_right (mem_ball.mp m).le (norm_nonneg (dyn c i)),
    mul_nonneg Ω.clear.pos.le (norm_nonneg (dyn c i))]

end Source

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
