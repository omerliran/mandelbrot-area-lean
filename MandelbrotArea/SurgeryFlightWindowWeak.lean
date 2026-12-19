module

public import MandelbrotArea.SurgeryFlightWindowHole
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
# Eliminating all weak visits in a single subdisk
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

@[expose] public def Avoid (c : ℂ) (k i : ℕ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∀ w ∈ U, (quad c)^[k] z ≠ (quad c)^[i] w

public lemma Avoid.mono (f : Avoid c k i U) (g : E ⊆ U) : Avoid c k i E :=
  fun z a w b ↦ f z (g a) w (g b)

@[expose] public def Marked (c : ℂ) (k : ℕ) (r ε : ℝ) (i : ℕ) : Prop :=
  i < k ∧ ‖critical i c‖ ≤ 4*r ∧ ε ≤ ‖dyn c (i+1)‖

public lemma refine_ball (a : y ∈ ball x (η/2*R)) (l : 0 < R) (b : θ ≤ η/2) :
    ball y (θ*R) ⊆ ball x (η*R) := by
  intro z u
  rw [mem_ball]
  linarith only [mem_ball.mp u,mem_ball.mp a,dist_triangle z y x,
    mul_le_mul_of_nonneg_right b l.le]

public lemma Source.rest (Ω : Source c k r R A B δ) (v : 0 < ε) (o : 0 < θ)
    (t : 256*θ ≤ ε) (m : ball x (θ*R) ⊆ ball c (R/128))
    (f : ∀ i ≤ k, ε*r < dist (critical i c) ((quad c)^[k] x)) (l : i < k)
    (w : ¬ Marked c k r (ε/4) i) : Avoid c k i (ball x (θ*R)) := by
  intro z a y b e
  have P := Ω.pos
  have Y := Ω.terminal (m a)
  rw [e] at Y
  have d : ‖critical i c‖ ≤ 4*r := by linarith only [Y,(Ω.comparable l.le (m b)).1]
  have T := Ω.motion le_rfl (by rw [Ω.final];linarith only [P])
    (m (mem_ball_self (mul_pos o Ω.clear.pos))) (m a) o.le (mem_ball.mp a).le
  have g : ‖dyn c (i+1)‖ ≤ ε/4 := le_of_not_ge (fun j ↦ w ⟨l,d,j⟩)
  have V := Ω.weak l.le g (m b)
  rw [e] at T
  linarith only [T,V,dist_triangle_left (critical i c) ((quad c)^[k] x) ((quad c)^[i] y),
    f i l.le,mul_le_mul_of_nonneg_right t P.le,mul_pos v P]

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
