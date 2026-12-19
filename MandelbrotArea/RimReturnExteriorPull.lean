module

public import MandelbrotArea.RimReturnExteriorSaturation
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
# The enlarged neighborhood is nice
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

namespace Collar
variable (H₁ : Collar c r ε R V)
include H₁

public lemma captured (l : 0 < k) (p : IsPreconnected S)
    (m : (S ∩ saturation c r R V).Nonempty) (v : z ∈ S)
    (a : Periods.Backward.Clear c z k (r/2))
    (u : MapsTo ((quad c)^[k]) S (saturation c r R V)) :
    S ⊆ saturation c r R V := by
  have t := u.mono_right H₁.outer
  obtain ⟨ψ,h,q⟩ := H₁.lift a (mem_ball_zero_iff.mp (t v)).le
  have w := t.mono_right H₁.core
  have b : S ⊆ ψ '' V :=
    H₁.branch h p ⟨z,v,_,w v,q⟩ w
  exact b.trans (H₁.absorbs ⟨k,l,ψ,h,rfl⟩ (m.mono fun _ t ↦ ⟨b t.1,t.2⟩))

public theorem pull (p : IsPreconnected S) (m : (S ∩ saturation c r R V).Nonempty)
    (u : MapsTo ((quad c)^[k]) S (saturation c r R V)) :
    S ⊆ saturation c r R V := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with e|e
    · subst k
      exact u
    by_cases d : ∃ i, 0 < i ∧ i < k ∧
        (((quad c)^[i] '' S) ∩ saturation c r R V).Nonempty
    · obtain ⟨i,t,a,v⟩ := d
      have w := p.image ((quad c)^[i]) (iterate_entire c i).continuous.continuousOn
      apply ih i a p m
      rw [mapsTo_iff_image_subset]
      apply ih (k-i) (by omega) w v
      rintro _ ⟨x,s,rfl⟩
      rw [← iterate_add_apply,Nat.sub_add_cancel a.le]
      exact u s
    by_contra h
    obtain ⟨z,v,b⟩ := Set.not_subset.mp h
    apply h (H₁.captured e p m v _ u)
    intro i a
    have j : (quad c)^[i] z ∉ saturation c r R V := by
      intro t
      rcases Nat.eq_zero_or_pos i with rfl|l
      · exact b t
      exact d ⟨i,l,a,_,mem_image_of_mem _ v,t⟩
    exact (half_lt_self H₁.pos).le.trans
      (le_of_not_gt fun q ↦ j (included (mem_ball_zero_iff.mpr q)))

public theorem saturated : Nice c r (saturation c r R V) :=
  ⟨H₁.pos,H₁.opened,H₁.connected,included,H₁.outer,fun p m h ↦ H₁.pull p m h⟩

end Collar

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
