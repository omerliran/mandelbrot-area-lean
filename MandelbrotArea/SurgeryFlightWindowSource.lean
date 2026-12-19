module

public import MandelbrotArea.SurgeryTerminalPackingRemainder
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
# The critical value disk at a shielded return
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

/-- The orbit is carried injectively up to time k. The source disk has
radius R, proportional to the square of the terminal scale r. -/
public structure Source (c : ℂ) (k : ℕ) (r R A B δ : ℝ) : Prop where
  returns : InfiniteReturns c
  shield : Shielded c k B
  final : ‖critical k c‖ = r
  clear : ClearDisk c k R
  earlier : ∀ i ≤ k, r ≤ A*‖critical i c‖
  scale : A*R = r^2
  norm : 1 ≤ A
  slope : δ ≤ ‖dyn c (k+1)‖

public theorem source (b : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k : ℕ} {δ : ℝ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ →
      Source c k ‖critical k c‖ (‖critical k c‖^2/A) A B δ := by
  obtain ⟨α,p,v,H⟩ := Extension.base b
  let A := 4/α^2
  have u : 1 ≤ A := by
    unfold A
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ p.le v 2]
  refine ⟨A,u,?_⟩
  intro c k δ s h e
  have G := H s.exceptional_mem.2 h
  refine ⟨s,h,rfl,?_,?_,mul_div_cancel₀ _ (by positivity),u,e⟩
  · rw [show ‖critical k c‖^2/A = (α*‖critical k c‖)^2/4 by unfold A; field_simp]
    exact G.clear
  intro i l
  unfold A
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (G.earlier i l) p.le,
    mul_le_mul_of_nonneg_right v (norm_nonneg (critical i c)),norm_nonneg (critical i c)]

namespace Source
variable (Ω : Source c k r R A B δ)
include Ω

public lemma pos : 0 < r := Ω.final ▸ norm_pos_iff.mpr (Ω.returns.no_center k)

public lemma width : R ≤ r^2 :=
  (le_mul_of_one_le_left Ω.clear.pos.le Ω.norm).trans_eq Ω.scale

public lemma injective (l : i ≤ k) : InjOn ((quad c)^[i]) (ball c R) :=
  Ω.clear.injective l

public lemma comparable (l : i ≤ k) (m : x ∈ ball c (R/128)) :
    ‖critical i c‖ ≤ 2*‖(quad c)^[i] x‖ ∧ ‖(quad c)^[i] x‖ ≤ 2*‖critical i c‖ := by
  have f := Ω.clear.orbit l (z:=x) (mem_closedBall.mpr
    (by linarith only [mem_ball.mp m,Ω.clear.pos]))
  rw [dist_eq_norm] at f
  constructor
  · linarith only [f,norm_sub_norm_le (critical i c) ((quad c)^[i] x),
      norm_sub_rev (critical i c) ((quad c)^[i] x)]
  linarith only [f,norm_sub_norm_le ((quad c)^[i] x) (critical i c),norm_nonneg (critical i c)]

public lemma deriv (l : i ≤ k) (m : x ∈ ball c (R/128)) :
    ‖deriv ((quad c)^[i]) x‖ ≤ 2*‖dyn c i‖ ∧
    ‖dyn c i‖ ≤ 2*‖deriv ((quad c)^[i]) x‖ :=
  (at_point Ω.clear.pos (Ω.injective l)
    (ball_subset_ball (by linarith only [Ω.clear.pos] : R/128 ≤ R/32) m)).2

end Source

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
