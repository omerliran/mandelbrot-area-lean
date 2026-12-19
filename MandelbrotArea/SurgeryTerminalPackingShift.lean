module

public import MandelbrotArea.SurgeryMassClockCoverage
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
# Transport of close pairs into a terminal return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TerminalPacking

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

public lemma prefix_inj (u : InjOn ((quad c)^[q]) (ball c r)) (l : j ≤ q) :
    InjOn ((quad c)^[j]) (ball c r) := by
  intro x a y b e
  apply u a b
  rw [← Nat.sub_add_cancel l,iterate_add]
  exact congrArg ((quad c)^[q-j]) e

public lemma lift_pair (v : 0 < r) (u : InjOn ((quad c)^[j]) (ball c r))
    (w : dist (critical i c) (critical j c) < r*‖dyn c j‖/128) :
    ∃ y ∈ ball c (r/32), (quad c)^[j] y = critical i c := by
  have X : critical i c ∈ ball ((quad c)^[j] c) (r/32*‖deriv ((quad c)^[j]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state c c j).2.deriv]
    change _ < r/32*‖dyn c j‖/4
    linarith only [w]
  exact koebe_quarter' ((iterate_entire c j).mono (subset_univ _))
    (u.mono (ball_subset_ball (by linarith only [v]))) X

public lemma at_point (v : 0 < r) (u : InjOn ((quad c)^[q]) (ball c r))
    (h : y ∈ ball c (r/32)) :
    dist ((quad c)^[q] y) (critical q c) ≤ r*‖dyn c q‖ ∧
    ‖deriv ((quad c)^[q]) y‖ ≤ 2*‖dyn c q‖ ∧
    ‖dyn c q‖ ≤ 2*‖deriv ((quad c)^[q]) y‖ := by
  have d := mem_ball.mp h
  have G := physical_growth ((iterate_entire c q).mono (subset_univ _)) u
    (z:=y) (by linarith only [v,d])
  rw [← critical_eq,(state c c q).2.deriv] at G
  change dist ((quad c)^[q] y) (critical q c) ≤ 2*dist y c*‖dyn c q‖ ∧
    ‖deriv ((quad c)^[q]) y‖ ≤ 2*‖dyn c q‖ at G
  refine ⟨G.1.trans (mul_le_mul_of_nonneg_right (by linarith only [v,d]) (norm_nonneg _)),G.2,?_⟩
  have m : ball y (r/2) ⊆ ball c r := by
    intro x t
    rw [mem_ball]
    linarith only [mem_ball.mp t,d,v,dist_triangle x y c]
  have H := (physical_growth ((iterate_entire c q).mono (subset_univ _)) (u.mono m)
    (z:=c) (by rw [dist_comm]; linarith only [v,d])).2
  rw [(state _ _ _).2.deriv] at H
  exact H

public theorem shifted (v : 0 < r) (u : InjOn ((quad c)^[q]) (ball c r))
    (l : j ≤ q) (d : ‖dyn c j‖ ≤ 4*‖dyn c i‖)
    (w : dist (critical i c) (critical j c) < r*‖dyn c j‖/128) :
    dist (critical (q-j+i) c) (critical q c) ≤ r*‖dyn c q‖ ∧
    ‖dyn c q‖ ≤ 16*‖dyn c (q-j+i)‖ := by
  have J := prefix_inj u l
  obtain ⟨z,h,e⟩ := lift_pair v J w
  obtain ⟨a,_,b⟩ := at_point v u h
  have A : (quad c)^[q] z = critical (q-j+i) c := by
    rw [critical_eq,iterate_add_apply,← critical_eq,← e,←iterate_add_apply,Nat.sub_add_cancel l]
  rw [A] at a
  refine ⟨a,?_⟩
  have B : ‖deriv ((quad c)^[q]) z‖ =
      ‖deriv ((quad c)^[q-j]) (critical i c)‖*‖deriv ((quad c)^[j]) z‖ := by
    rw [← e,← norm_mul,← deriv_comp z (state c _ _).2.differentiableAt
      (state c z j).2.differentiableAt,← iterate_add,Nat.sub_add_cancel l]
  rw [dyn_add c i (q-j),norm_mul]
  rw [B] at b
  have g := (at_point v J h).2.1
  have U := norm_nonneg (deriv ((quad c)^[q-j]) (critical i c))
  linarith only [b,mul_le_mul_of_nonneg_left d U,mul_le_mul_of_nonneg_left g U]

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
