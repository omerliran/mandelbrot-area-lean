module

public import MandelbrotArea.RimReturnGapNearTotal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Concentration of cumulative gains at a common short period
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace NearlyNeutral
variable {N : ℕ}

/-- At arbitrary subsets of comparable visits the gain is concentrated
near actual periodic points with a common short return time. Neither the
number of labels nor the proportion depends on the target accuracy,
the size of the time fraction or the required number of visits. -/
public theorem concentration (u : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, ∃ N : ℕ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ (b M : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
      ∀ᶠ k in atTop, Shielded c k B →
        (periods c k (α*‖critical k c‖) κ).card < N ∧
        ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
        δ ≤ ∑ i ∈ I, Contacts.gain c i →
        ∃ q ∈ periods c k (α*‖critical k c‖) κ, ∃ V : Finset ℕ, V ⊆ I ∧ M < V.card ∧
          δ < 2*(N:ℝ)*∑ i ∈ V, Contacts.gain c i ∧
          ∀ i ∈ V, ‖dyn c (i+1)‖ < ε ∧ Hit c i k q b ε := by
  obtain ⟨α,κ,N,p,o,a,w,F,G⟩ := shielded u t
  refine ⟨α,κ,N,p,o,a,w,?_⟩
  intro c s f b M ε δ e d
  obtain ⟨θ,h,H⟩ := G b ε e
  let ξ := min θ ε
  have P : 0 < ξ := lt_min h e
  have Y : 0 < δ/(2*(N:ℝ)+1) := by positivity
  filter_upwards [strong_mass s f u t (half_pos d) P,bounded s f u t Y M] with k W Z
  intro K
  refine ⟨F s K,?_⟩
  intro I X D
  have R := W K (I.filter (fun i ↦ ξ ≤ ‖dyn c (i+1)‖)) (by
    intro i l
    obtain ⟨j,y⟩ := Finset.mem_filter.mp l
    exact ⟨(X i j).1,(X i j).2,y⟩)
  obtain ⟨q,Q,V,m,A,J⟩ := collect (b:=b) (ε:=ε) s.exceptional_mem.2 d (F s K) D R
    (fun i j l ↦ H s K (X _ j).1 (X _ j).2 (l.le.trans (min_le_left _ _)))
  refine ⟨q,Q,V,m,?_,A,fun i j ↦ ⟨(J i j).1.trans_le (min_le_right _ _),(J i j).2⟩⟩
  by_contra! x
  have S := Z K V x (fun i j ↦ X i (m j))
  have C := Finset.sum_nonneg (s:=V) (fun i _ ↦ gain_nonneg s.exceptional_mem.2 i)
  linarith only [A,C,(lt_div_iff₀ (by positivity)).mp S]

public theorem coverage (s : InfiniteReturns c) (u : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < ε) (d : 0 < δ) (b M : ℕ)
    (h : ∃ᶠ k in atTop, Shielded c k B ∧
      ∃ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) ∧
        δ ≤ ∑ i ∈ I, Contacts.gain c i ∧
        ∀ q : ℕ, ∀ V : Finset ℕ, V ⊆ I →
          (∀ i ∈ V, ‖dyn c (i+1)‖ < ε ∧ Hit c i k q b ε) → V.card ≤ M) :
    Ample c := by
  by_contra f
  obtain ⟨_,_,_,_,_,_,_,H⟩ := concentration u t
  obtain ⟨k,⟨a,I,U,W,J⟩,G⟩ := (h.and_eventually (H s f b M ε δ e d)).exists
  obtain ⟨q,_,V,y,l,_,L⟩ := (G a).2 I U W
  exact l.not_ge (J q V y L)

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
