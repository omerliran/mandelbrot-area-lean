module

public import MandelbrotArea.RimReturnGapSweepFinite
public import MandelbrotArea.RimReturnGapTubeQuiet
public import MandelbrotArea.RescaleRetreatCutoff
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
# At a protected phase scale the total gain of strong visits vanishes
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

public theorem gains (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (d : 0 < δ) :
    ∀ᶠ k in atTop, Shielded c k B →
      ∀ i ≤ k, ‖critical i c‖ ≤ T*‖critical k c‖ → Contacts.gain c i < δ := by
  obtain ⟨N,F⟩ := eventually_atTop.mp (PhaseTube.quiet s.exceptional_mem f
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b) d)
  obtain ⟨i,_,M⟩ := (Finset.range (N+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have P := norm_pos_iff.mpr (s.no_center i)
  have t₀ := one_pos.trans_le t
  filter_upwards [Span.Retreat.shrinking s b (show 0 < ‖critical i c‖/(2*T) by positivity)] with k H
  intro h j l y
  apply F j _ (Sweep.inherited h l y)
  by_contra! U
  have W := M j (Finset.mem_range.mpr (by omega))
  linarith only [P,W,y,(le_div_iff₀ (by positivity)).mp (H h)]

public theorem bounded (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (d : 0 < δ) (N : ℕ) :
    ∀ᶠ k in atTop, Shielded c k B →
      ∀ I : Finset ℕ, I.card ≤ N →
        (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
        ∑ i ∈ I, Contacts.gain c i < δ := by
  let ε := δ/((N:ℝ)+1)
  have e : 0 < ε := by unfold ε;positivity
  filter_upwards [gains s f b t e] with k H
  intro h I l u
  have W : ∑ i ∈ I, Contacts.gain c i ≤ ∑ _ ∈ I, ε :=
    Finset.sum_le_sum fun i a ↦ (H h _ (u _ a).1 (u _ a).2).le
  rw [Finset.sum_const,nsmul_eq_mul] at W
  have E : (I.card:ℝ) ≤ N := by exact_mod_cast l
  have C : ((N:ℝ)+1)*ε = δ := mul_div_cancel₀ _ (by positivity)
  exact W.trans_lt ((mul_lt_mul_of_pos_right (by linarith only [E]) e).trans_eq C)

public theorem strong_mass (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (d : 0 < δ) (e : 0 < ε) :
    ∀ᶠ k in atTop, Shielded c k B →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ε ≤ ‖dyn c (i+1)‖) →
        ∑ i ∈ I, Contacts.gain c i < δ := by
  obtain ⟨N,H⟩ := Sweep.count b t e
  filter_upwards [bounded s f b t d N] with k G
  intro h I l
  exact G h I (H s h l) (fun i p ↦ ⟨(l _ p).1,(l _ p).2.1⟩)

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
