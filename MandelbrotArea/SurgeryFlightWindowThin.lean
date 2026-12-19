module

public import MandelbrotArea.SurgeryFlightWindowStrong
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
# Excluding the marked times on a uniform subdisk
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

public theorem thin (a : 1 ≤ A) (b : 1 ≤ B) (p : 0 < μ) (v : 0 < η) (u : η ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ {c x : ℂ} {k i : ℕ} {r R δ : ℝ},
      Source c k r R A B δ → ball x (η*R) ⊆ ball c (R/128) →
      Marked c k r μ i →
      ∃ z : ℂ, ball z (θ*R) ⊆ ball x (η*R) ∧ Avoid c k i (ball z (θ*R)) := by
  obtain ⟨ε,e,H⟩ := one a b p v u
  let θ := min (η/2) (ε/128)
  have t : 0 < θ := by unfold θ; positivity
  have q : θ ≤ η/2 := min_le_left _ _
  have z : θ ≤ ε/128 := min_le_right _ _
  refine ⟨θ,t,by linarith only [q,v],?_⟩
  intro c x k i r R δ Ω m f
  obtain ⟨y,h,G⟩ := H Ω (m (mem_ball_self (mul_pos v Ω.clear.pos))) f
  have J := refine_ball h Ω.clear.pos q
  have S := J.trans m
  refine ⟨y,J,?_⟩
  intro w W z' Z E
  have o := Ω.pos
  have Y := S (mem_ball_self (mul_pos t Ω.clear.pos))
  have U := Ω.motion le_rfl (by rw [Ω.final]; linarith only [o]) Y (S W) t.le (mem_ball.mp W).le
  have V := Ω.motion f.1.le f.2.1 Y (S Z) t.le (mem_ball.mp Z).le
  rw [E] at U
  linarith only [G,U,V,mul_le_mul_of_nonneg_right z o.le,
    dist_triangle_left ((quad c)^[k] y) ((quad c)^[i] y) ((quad c)^[i] z')]

public theorem many (a : 1 ≤ A) (b : 1 ≤ B) (p : 0 < μ) (v : 0 < η) (u : η ≤ 1) (N : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ {c x : ℂ} {k : ℕ} {r R δ : ℝ} {I : Finset ℕ},
      Source c k r R A B δ → ball x (η*R) ⊆ ball c (R/128) →
      I.card ≤ N → (∀ i ∈ I, Marked c k r μ i) →
      ∃ z : ℂ, ball z (θ*R) ⊆ ball x (η*R) ∧ ∀ i ∈ I, Avoid c k i (ball z (θ*R)) := by
  induction N generalizing η with
  | zero =>
    refine ⟨η,v,u,?_⟩
    intro c x k r R δ I _ _ e _
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e)]
    exact ⟨x,Subset.rfl,by simp⟩
  | succ N ih =>
    obtain ⟨θ,t,d,G⟩ := thin a b p v u
    obtain ⟨ρ,q,j,H⟩ := ih t (d.trans u)
    refine ⟨ρ,q,j,?_⟩
    intro c x k r R δ I Ω m h F
    rcases I.eq_empty_or_nonempty with rfl|⟨i,e⟩
    · obtain ⟨y,l,_⟩ := H (I:=∅) Ω (x:=x)
        (Subset.trans (ball_subset_ball (mul_le_mul_of_nonneg_right
          d Ω.clear.pos.le)) m) (by simp) (by simp)
      exact ⟨y,l.trans (ball_subset_ball (mul_le_mul_of_nonneg_right
        d Ω.clear.pos.le)),by simp⟩
    obtain ⟨y,l,f⟩ := G Ω m (F _ e)
    have Q : (I.erase i).card ≤ N := by rw [Finset.card_erase_of_mem e]; omega
    obtain ⟨z,r',V⟩ := H Ω (l.trans m) Q (fun _ j ↦ F _ (Finset.mem_erase.mp j).2)
    refine ⟨z,r'.trans l,?_⟩
    intro w j
    by_cases g : w = i
    · exact g.symm ▸ f.mono r'
    exact V _ (Finset.mem_erase.mpr ⟨g,j⟩)

end FlightWindow

end
end MandelbrotArea.Periods.Surgery
