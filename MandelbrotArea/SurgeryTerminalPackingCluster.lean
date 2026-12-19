module

public import MandelbrotArea.SurgeryTerminalPackingShift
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
# A fixed finite set of possible close encounter lags at shielded times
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

public lemma room (b : 1 ≤ B) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ {c : ℂ} {k : ℕ}, c ∉ attracting → Shielded c k B →
      InjOn ((quad c)^[k+1]) (ball c (σ*‖critical k c‖^2)) ∧
      σ*‖critical k c‖^2*‖dyn c (k+1)‖ ≤ ‖critical k c‖^2 := by
  obtain ⟨α,p,v,F⟩ := Extension.base b
  refine ⟨α^2/64,by positivity,by linarith only [pow_le_pow_left₀ p.le v 2],?_⟩
  intro c k s h
  have H := (F s h).clear
  refine ⟨WideFlat.next_injective H (le_of_eq (by ring)),?_⟩
  rw [critical_step]
  linarith only [mul_le_mul_of_nonneg_right (H.slope le_rfl) (norm_nonneg (critical k c)),
    sq_nonneg ‖critical k c‖]

/-- The same bounded set of lags works throughout the orbit, at all
distances from the terminal point and at all derivative scales. -/
public theorem lags (b : 1 ≤ B) (p : 0 < δ) :
    ∃ (σ : ℝ) (M : ℕ), 0 < σ ∧ σ ≤ 1 ∧ ∀ {c : ℂ} {k : ℕ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ →
      ∃ S : Finset ℕ, S.card ≤ M ∧ ∀ i j, i ≤ j → j ≤ k →
        ‖dyn c (j+1)‖ ≤ 4*‖dyn c (i+1)‖ →
        dist (critical (i+1) c) (critical (j+1) c) <
          σ*‖critical k c‖^2*‖dyn c (j+1)‖ → k-j+i ∈ S := by
  obtain ⟨ρ,o,v,H⟩ := room b
  obtain ⟨M,V⟩ := Sweep.count b (show (1:ℝ) ≤ 2 by norm_num) (show 0 < δ/16 by positivity)
  refine ⟨ρ/128,M,by positivity,by linarith only [v],?_⟩
  intro c k s h u
  let S := (Finset.range (k+1)).filter fun i ↦
    ‖critical i c‖ ≤ 2*‖critical k c‖ ∧ δ/16 ≤ ‖dyn c (i+1)‖
  refine ⟨S,V s h (fun _ t ↦ ⟨Nat.le_of_lt_succ (Finset.mem_range.mp
    (Finset.mem_filter.mp t).1),(Finset.mem_filter.mp t).2⟩),?_⟩
  intro i j l m e x
  have r := norm_pos_iff.mpr (s.no_center k)
  obtain ⟨Y,W⟩ := H s.exceptional_mem.2 h
  have f := shifted (by positivity) Y (Nat.succ_le_succ m) e (by linarith only [x])
  rw [show k+1-(j+1)+(i+1) = k-j+i+1 by omega] at f
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,by linarith only [u,f.2]⟩
  have g := dist_triangle (critical (k-j+i+1) c) (critical (k+1) c) c
  rw [square_distance,square_distance] at g
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [g,f.1,W,pow_pos r 2]

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
