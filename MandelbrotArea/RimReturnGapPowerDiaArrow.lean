module

public import MandelbrotArea.RimReturnGapPowerDiaField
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
# Unique assignment of each visit to a full return branch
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

@[expose] public def Arrow (c : ℂ) (i m : ℕ) (R δ : ℝ) : Prop :=
  m ≤ i ∧ ∃ g, Window c 0 i m R δ g ∧ Window c 0 m m R δ g

public lemma Window.agrees (h : Window c 0 i m R δ g) (b : Window c 0 i m R δ f)
    (d : 0 < δ) : EqOn g f Renorm.disk := by
  have e := coord_inside h.chart.pos _ (mem_ball.mpr
    (show dist (critical i c) 0 < R by linarith only [h.endpt,mul_pos d h.chart.pos]))
  intro z u
  obtain ⟨y,v⟩ := coord_at h.chart u
  have W := lens h.chart b.chart e e (h.base.trans b.base.symm) ⟨y,y⟩
  rwa [comp_apply,comp_apply,v] at W

public lemma Arrow.obstructs (h : Arrow c i m R δ) (d : 0 < δ)
    (u : Window c 0 i j R δ f) (l : j ≤ i) : j ≤ m := by
  by_contra! a
  obtain ⟨_,g,V,K⟩ := h
  obtain ⟨v,e,w⟩ := K.contains d
  have t := (u.before l a.le).agrees V d e
  have Y : quad c (cut c f j (m+1) v) = c := by
    have Z := t.trans w
    rw [cut,comp_apply,show j-m=j-(m+1)+1 by omega,iterate_succ_apply'] at Z
    exact Z
  apply Backward.omit_origin (u.before l a).chart (Nat.succ_pos m)
  refine ⟨v,e,?_⟩
  rw [quad,add_eq_right] at Y
  exact sq_eq_zero_iff.mp Y

public lemma Arrow.unique (h : Arrow c i m R δ) (u : Arrow c i j R δ)
    (d : 0 < δ) : m = j := by
  exact (u.obstructs d h.2.choose_spec.1 h.1).antisymm
    (h.obstructs d u.2.choose_spec.1 u.1)

public theorem Field.arrow (a : Field c k T R δ) (l : i ≤ k) (u : ‖critical i c‖ < R) :
    ∃! m, Arrow c i m R δ := by
  have H : ∃ m, Arrow c i m R δ := by
    by_cases b : ∃ g, Window c 0 i i R δ g
    · obtain ⟨g,Y⟩ := b
      exact ⟨i,le_rfl,g,Y,Y⟩
    have q : ‖(0:ℂ)‖ ≤ (1-δ)*R := by
      rw [norm_zero];exact mul_nonneg (sub_nonneg.mpr a.cap) a.pos.le
    obtain ⟨m,h,g,W,v⟩ := first a.margin a.pos q
      (by rw [dist_zero_right];exact a.inside i l u) (le_refl i) b
    exact ⟨m,h.le,g,W,W.anchor a (h.le.trans l) v⟩
  obtain ⟨m,y⟩ := H
  exact ⟨m,y,fun _ z ↦ z.unique y a.margin⟩

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
