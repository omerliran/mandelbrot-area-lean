module

public import MandelbrotArea.RimReturnExteriorMean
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
# Exterior first-return domains and their countability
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

public structure Branch (c : ℂ) (r : ℝ) (U : Set ℂ) (k : ℕ) (ψ : ℂ → ℂ) : Prop where
  nice : Nice c r U
  pos : 0 < k
  inv : CentralInverse c k (1024*r) ψ
  buffer : MapsTo ψ (ball 0 (256*r)) (U \ closedBall 0 (r/4))
  misses : ∀ j, 0 < j → j < k → Disjoint ((quad c)^[j] '' (ψ '' U)) U

@[expose] public def domains (c : ℂ) (r : ℝ) (U : Set ℂ) : Set (Set ℂ) :=
  {D | ∃ k ψ, Branch c r U k ψ ∧ D = ψ '' U}

namespace Branch
variable (h₁ : Branch c r U k ψ)
include h₁

public lemma small : U ⊆ ball 0 (256*r) :=
  h₁.nice.outer.trans (ball_subset_ball (by linarith only [h₁.nice.pos]))

public lemma span : U ⊆ ball 0 (1024*r) :=
  h₁.nice.outer.trans (ball_subset_ball (by linarith only [h₁.nice.pos]))

public lemma contained : ψ '' U ⊆ U \ closedBall 0 (r/4) :=
  (h₁.buffer.mono_left h₁.small).image_subset

public lemma opened : IsOpen (ψ '' U) := open_image h₁.inv h₁.nice.opened h₁.span

public lemma inhabited : (ψ '' U).Nonempty :=
  ⟨ψ 0,mem_image_of_mem _ (h₁.nice.inner (mem_ball_self h₁.nice.pos))⟩

public lemma back (a : z ∈ ψ '' U) : (quad c)^[k] z ∈ U ∧ ψ ((quad c)^[k] z) = z := by
  obtain ⟨w,m,rfl⟩ := a
  rw [h₁.inv.inv w (h₁.span m)]
  exact ⟨m,rfl⟩

public lemma unique (h₂ : Branch c r U i φ) (a : z ∈ ψ '' U) (b : z ∈ φ '' U) : k = i := by
  by_contra j
  rcases Ne.lt_or_gt j with q|q
  · exact Set.disjoint_left.mp (h₂.misses k h₁.pos q)
      (mem_image_of_mem _ b) (h₁.back a).1
  exact Set.disjoint_left.mp (h₁.misses i h₂.pos q)
    (mem_image_of_mem _ a) (h₂.back b).1

public lemma agrees (h₂ : Branch c r U i φ) (a : z ∈ ψ '' U) (b : z ∈ φ '' U) :
    ψ '' U ⊆ φ '' U := by
  obtain rfl := h₁.unique h₂ a b
  have s := h₁.nice.connected.image ψ (h₁.inv.ana.continuousOn.mono h₁.span)
  have u : MapsTo ((quad c)^[k]) (ψ '' U) (ball 0 (2*r)) :=
    fun _ t ↦ h₁.nice.outer (h₁.back t).1
  have p : 2*r < 1024*r := by linarith only [h₁.nice.pos]
  exact fun x m ↦ ⟨_,(h₁.back m).1,trace h₂.inv p s a (h₂.back b).2 u x m⟩

end Branch

public lemma separated (c : ℂ) (r : ℝ) (U : Set ℂ) :
    (domains c r U).PairwiseDisjoint id := by
  rintro _ ⟨k,ψ,p,rfl⟩ _ ⟨j,φ,q,rfl⟩ n
  exact Set.disjoint_left.mpr fun _ a b ↦ n
    (Subset.antisymm (p.agrees q a b) (q.agrees p b a))

public instance domain_countable (c : ℂ) (r : ℝ) (U : Set ℂ) :
    Countable ↑(domains c r U) := by
  apply countable_coe_iff.mpr
  apply (separated c r U).countable_of_isOpen
  · rintro _ ⟨_,_,p,rfl⟩
    exact p.opened
  rintro _ ⟨_,_,p,rfl⟩
  exact p.inhabited

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
