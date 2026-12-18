module

public import MandelbrotArea.RimReturnGapPowerDiaArrow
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
# A finite set of inverse depths for all visits to one scale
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

public lemma Arrow.anchor (h : Arrow c i m R δ) (l : i ≤ k) :
    m ∈ anchors c k R δ :=
  mem_anchors.mpr ⟨h.1.trans l,h.2.choose,h.2.choose_spec.2⟩

public lemma Arrow.chart (h : Arrow c i m R δ) (d : 0 < δ) (u : Window c 0 m m R δ g) :
    Window c 0 i m R δ g := by
  obtain ⟨_,f,Y,Z⟩ := h
  refine ⟨u.chart,u.zero,Y.endpt,?_⟩
  rw [u.agrees Z d (coord_inside Y.chart.pos _ (mem_ball.mpr
    (by linarith only [Y.endpt,mul_pos d Y.chart.pos]))),Y.base]

public structure Book (c : ℂ) (k : ℕ) (T R δ θ : ℝ) (N : ℕ) : Prop where
  field : Field c k T R δ
  count : (anchors c k R δ).card ≤ N
  strong : ∀ m ∈ anchors c k R δ, θ < ‖dyn c (m+1)‖
  time : ∀ {i m : ℕ}, Arrow c i m R δ →
    θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖

public theorem book (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ δ θ : ℝ, ∃ N : ℕ, 0 < δ ∧ 0 < θ ∧ ∀ {c : ℂ} {k : ℕ},
      InfiniteReturns c → Shielded c k B → ∃ R, Book c k T R δ θ N := by
  obtain ⟨δ,d,L⟩ := field b t
  obtain ⟨θ,p,F⟩ := uniform d
  obtain ⟨N,U⟩ := Sweep.count b (show 1 ≤ 2*T by linarith only [t]) p
  refine ⟨δ,θ,N,d,p,?_⟩
  intro c k s h
  obtain ⟨R,a⟩ := L s h
  have W (m) (u : m ∈ anchors c k R δ) : θ < ‖dyn c (m+1)‖ := by
    obtain ⟨_,g,H⟩ := mem_anchors.mp u
    have V := F s le_rfl H
    rw [mul_comm θ] at V
    exact lt_of_mul_lt_mul_left V (by positivity)
  refine ⟨R,a,U s h ?_,W,?_⟩
  · intro i y
    obtain ⟨l,g,G⟩ := mem_anchors.mp y
    have q := G.endpt
    rw [dist_zero_right] at q
    exact ⟨l,by linarith only [q,a.upper,mul_pos d a.pos],(W i y).le⟩
  intro i m o
  exact F s o.1 o.2.choose_spec.1

public theorem Book.assigned (h : Book c k T R δ θ N) (l : i ≤ k)
    (u : ‖critical i c‖ < R) :
    ∃! m, m ∈ anchors c k R δ ∧ Arrow c i m R δ ∧
      θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖ ∧
      ∀ g, Window c 0 m m R δ g → Window c 0 i m R δ g := by
  obtain ⟨m,e,U⟩ := h.field.arrow l u
  exact ⟨m,⟨e.anchor l,e,h.time e,fun _ ↦ e.chart h.field.margin⟩,fun _ w ↦ U _ w.2.1⟩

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
