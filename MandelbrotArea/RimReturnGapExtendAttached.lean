module

public import MandelbrotArea.RimReturnGapExtendUnique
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
# Controlling earlier images on one connected preimage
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

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

@[expose] public def Free (c x : ℂ) (q : ℕ) (L δ : ℝ) :=
  ∀ j < q, ‖dyn c j‖ ≤ δ → δ*L^2 < dist (critical j c) x

@[expose] public def Attached (c x z : ℂ) (q : ℕ) (L δ : ℝ) :=
  ∃ U : Set ℂ, IsPreconnected U ∧ x ∈ U ∧ z ∈ U ∧
    ∀ w ∈ U, dist ((quad c)^[q] w) x ≤ δ*L^2/4096

public lemma Attached.refl (p : dist ((quad c)^[q] x) x ≤ δ*L^2/4096) :
    Attached c x x q L δ :=
  ⟨{x},isPreconnected_singleton,by simp,by simp,fun _ h ↦ mem_singleton_iff.mp h ▸ p⟩

public lemma Attached.grow (h : Attached c x z q L δ)
    (v : IsPreconnected V) (y : z ∈ V) (e : w ∈ V)
    (b : ∀ w ∈ V, dist ((quad c)^[q] w) x ≤ δ*L^2/4096) :
    Attached c x w q L δ := by
  obtain ⟨U,a,i,l,g⟩ := h
  refine ⟨U ∪ V,IsPreconnected.union _ l y a v,Or.inl i,Or.inr e,?_⟩
  intro y u
  exact u.elim (g y) (b y)

public lemma Attached.value (h : Attached c x z q L δ) :
    dist ((quad c)^[q] z) x ≤ δ*L^2/4096 := by
  obtain ⟨_,_,_,v,b⟩ := h
  exact b _ v

public lemma Attached.transfer (h : Attached c x z q L δ) (g : Guided c n k L η)
    (j : i ≤ k) (l : i < q) (a : δ < ‖dyn c i‖)
    (b : dist (critical i c) x ≤ δ*L^2/1024)
    (u : dist ((quad c)^[q-i] z) c < L^2/128) :
    dist ((quad c)^[q-i] x) c ≤ L^2/128 := by
  obtain ⟨U,t,m,p,V⟩ := h
  by_contra! D
  obtain ⟨w,y,e⟩ := t.intermediate_value (f:=fun z ↦ dist ((quad c)^[q-i] z) c) p m
    (by simp only [dist_eq_norm]; exact ((((iterate_entire c (q-i)).mono (subset_univ U)).continuousOn).sub continuousOn_const).norm)
    (show L^2/128 ∈ Icc _ _ from ⟨u.le,D.le⟩)
  change dist ((quad c)^[q-i] w) c = L^2/128 at e
  have H : dist ((quad c)^[q] w) (critical i c) < (L^2/128)*‖dyn c i‖/4 := by
    linarith only [V w y,b,dist_triangle_right ((quad c)^[q] w) (critical i c) x,
      mul_lt_mul_of_pos_right a (sq_pos_of_pos g.pos),
      (dist_nonneg.trans b)]
  have R : (quad c)^[q] w ∈ ball ((quad c)^[i] c)
      ((L^2/128)*‖deriv ((quad c)^[i]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state c c i).2.deriv]
    exact H
  have N := (Rotor.clear g).injective j
  have O : L^2/128 < L^2/4 := by linarith only [sq_pos_of_pos g.pos]
  obtain ⟨v,G,F⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    (N.mono (ball_subset_ball O.le)) R
  have f := N (ball_subset_ball O.le G) (mem_ball.mpr (e.trans_lt O))
    (F.trans (by rw [← iterate_add_apply,Nat.add_sub_of_le l.le]))
  exact (mem_ball.mp G).ne (f ▸ e)

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
