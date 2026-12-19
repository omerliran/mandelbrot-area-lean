module

public import MandelbrotArea.RimReturnExteriorPacket
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A large fixed disk excludes every analytic germ at a deep return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Sweep
variable {X₀ : ℝ} {ℋ : ℂ → ℂ}

open Test.Flight.Jet
variable {N : ℕ} {b₁ : Fin (N+1) → ℂ} {P : ℝ}

/-- A bounded transfer defect excludes *all* analytic regular parts at
sufficient depth when the central signal is bounded away from zero.
There is no hypothesis on any derivative sum or Taylor remainder. -/
public theorem exclude (k : 1 ≤ K) (p : 0 ≤ X₀) :
    ∃ T : ℝ, K ≤ T ∧ ∀ {c a v : ℂ} {n : ℕ} {F ℋ : ℂ → ℂ},
      ‖c‖ ≤ 2 → 0 < n → Scale c n ‖critical n c‖ K →
      Contacts.Deep c n (1000*T) → Test.Budget c 0 F X₀ →
      Test.View (critical n c) 0 F ℋ a v T → ‖a‖ ≤ 2 → ‖v‖ ≤ 2 →
      1 ≤ 2*K*‖ℋ 0‖ → False := by
  obtain ⟨C,W,c₀,w,g⟩ := propagate k p
  obtain ⟨N,n₀⟩ := order (by positivity : 0 < C*(2*K+1))
  obtain ⟨D,h⟩ := Test.Flight.Jet.Packet.bounded K (2*K*X₀) (4*K) N
  let P := max 1 D
  have p₀ : 1 ≤ P := le_max_left _ _
  let R := max W (max (2*P) (expense (C*(2*K+1)) N*P))
  have j₁ : W ≤ R := le_max_left _ _
  have j₂ : 2*P ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have j₃ : expense (C*(2*K+1)) N*P ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨L,l,y⟩ := g _ j₁
  let T := max K (max (2*R) L)
  have t₁ : 2*R ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have t₂ : L ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T,le_max_left _ _,?_⟩
  intro c a v n F ℋ e j s d b u a₀ v₀ m
  have z {M : ℝ} := y (M:=M) e j s (Powers.weaker d (by linarith only [l,t₂])) b t₁ u a₀ v₀
  have r : 1 ≤ R := by linarith only [w,j₁]
  have a₁ := u.analytic.mono (ball_subset_ball (by linarith only [t₁,r] : R/2 ≤ T))
  obtain ⟨b₁,q,x⟩ := dominant k c₀ r (zero_lt_one.trans_le p₀) j₃
    (by linarith only [j₂]) n₀ a₁ m z
  have p₁ : P ≤ T := by linarith only [j₂,t₁,r]
  obtain ⟨f,t⟩ := packet k p p₀ p₁ e j s (Powers.weaker d
    (by linarith only [p₁])) b u a₀ v₀ q x
  exact (h f).not_ge ((le_max_right _ _).trans t.ge)

end Sweep

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
