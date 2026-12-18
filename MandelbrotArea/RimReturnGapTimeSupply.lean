module

public import MandelbrotArea.RimReturnGapTimeComparable
public import MandelbrotArea.RescaleRetreatCutoff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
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
# A common factor for early visits when the factor twelve landings are absent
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem supply (s : InfiniteReturns c) (b : 1 ≤ B) (p : 0 < m)
    (h : ∃ᶠ n in atTop, Shielded c n B ∧ ¬Early c n m factor) :
    ∃ A : ℝ, 0 < A ∧ Supply c A := by
  have a := one_pos.trans_le scale_one
  have d : 0 < steep m := by unfold steep; positivity
  refine ⟨24*10^60*(256*scaleCost*B^2*steep m),by positivity,?_⟩
  intro δ v
  have W := Retreat.shrinking s b (show 0 < δ/(12*10^60) by positivity)
  obtain ⟨n,⟨x,y⟩,z⟩ := (h.and_eventually W).exists
  obtain ⟨q,u,_,w,e,g⟩ := comparable s b p x y
  refine ⟨q,u,w,?_,g⟩
  have D := (le_div_iff₀ (by norm_num : (0:ℝ) < 12*10^60)).mp (z x)
  linarith only [D,e,v]

public theorem no_supply (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ¬∃ A : ℝ, 0 < A ∧ Supply c A) (p : 0 < m) :
    ∀ᶠ n in atTop, Shielded c n B → Early c n m factor := by
  by_contra! e
  apply h
  apply TimeGap.supply s b p
  simpa using e

public theorem all_last (b : 1 ≤ B) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, InfiniteReturns c → (¬∃ A : ℝ, 0 < A ∧ Supply c A) →
      ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, Shielded c n B → Last c n m T := by
  obtain ⟨T,t,H⟩ := forward b (show 1 ≤ factor by norm_num [factor])
  refine ⟨T,t,?_⟩
  intro c s h m p
  filter_upwards [no_supply s b h p] with n G
  exact fun v ↦ H s.exceptional_mem.2 v p (G v)

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
