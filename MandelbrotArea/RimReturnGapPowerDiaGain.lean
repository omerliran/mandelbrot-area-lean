module

public import MandelbrotArea.RimReturnGapPowerDiaMarked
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
# Simultaneous directional contacts forced by a late parameter gain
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

open Surgery.LocalProduct
variable {V₀ : ℝ}

public lemma low (s : InfiniteReturns c) (a : 0 < A) (b : ‖dyn c (n+1)‖ ≤ B)
    (t : dist (critical i c) (critical n c) ≤ ‖critical n c‖)
    (h : Witness c n i j K V₀) (l : A*Span.scaleCost ≤ K) :
    A*‖dyn c (i+1)‖ < 2*‖dyn c (n+1)‖ ∧ A*‖dyn c (i+1)‖ < 2*B := by
  have y := norm_pos_iff.mpr (s.no_center n)
  have k : ‖critical i c‖ ≤ 2*‖critical n c‖ := by
    have w := dist_triangle (critical i c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at w
    linarith only [t,w]
  have d : A*‖dyn c i‖ < ‖dyn c n‖ := by
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans Span.scale_one)
    linarith only [Surgery.ResidualProduct.witness_ratio s.exceptional_mem.2 h,
      mul_le_mul_of_nonneg_right l (norm_nonneg (dyn c i))]
  suffices v : A*‖dyn c (i+1)‖ < 2*‖dyn c (n+1)‖ by exact ⟨v,by linarith only [v,b]⟩
  simp only [dyn_succ,norm_mul,Complex.norm_two]
  linarith only [mul_lt_mul_of_pos_right d y,
    mul_le_mul_of_nonneg_right k (show 0 ≤ A*‖dyn c i‖ by positivity)]

@[expose] public def Pressure (c : ℂ) (n q : ℕ) (H₀ δ A ε V₀ : ℝ) : Prop :=
  ∃ i j : ℕ, 2*i+j < n ∧ (∀ m ≤ n, Visits.Low c H₀ m → i+j+m < n) ∧
    dist (critical i c) (critical n c) ≤ ε*‖critical n c‖ ∧
    A*‖dyn c (i+1)‖ < ‖dyn c (n+1)‖ ∧
    Disks c n i j q δ A ε V₀

public theorem gain (p : 0 < τ) (b : 0 < B) (w : 2 ≤ H₀)
    (d : 0 < δ) (a : 0 < A) (e : 0 < ε) (q : ℕ) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → τ ≤ Contacts.gain c n →
        Pressure c n q H₀ δ A ε V₀ := by
  obtain ⟨C,η,θ,P,u,y,F⟩ := disks d a e q
  let L := max (2*A) (2*B/θ)
  let K := max Span.scaleCost (max (L*Span.scaleCost) (A*C*Span.scaleCost))
  have v : 2*A ≤ L := le_max_left _ _
  have Y : 2*B/θ ≤ L := le_max_right _ _
  have Z := (lt_mul_of_one_lt_left a (show (1:ℝ) < 2 by norm_num)).trans_le v
  have r : 0 < L := a.trans Z
  have t : Span.scaleCost ≤ K := le_max_left _ _
  have X : L*Span.scaleCost ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have D : A*C*Span.scaleCost ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨V₀,l,G⟩ := Surgery.ResidualProduct.obstruction p t w
  refine ⟨C*V₀,mul_pos P (one_pos.trans_le l),?_⟩
  intro c s h
  filter_upwards [G s.exceptional_mem h b,Surgery.ResidualProduct.relative (B:=B)
    s.exceptional_mem h p l (lt_min u (lt_min e one_pos))] with n R U
  intro W M
  obtain ⟨i,j,T⟩ := R W M
  have H := (U W M T.witness).le
  have E := H.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have N := H.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have Z₀ := N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have L₀ := N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  rw [one_mul] at L₀
  obtain ⟨J,Q⟩ := low s r W L₀ T.witness X
  refine ⟨i,j,T.early,fun _ n ↦ T.low n,Z₀,?_,F s T.witness D E ?_⟩
  · linarith only [J,mul_le_mul_of_nonneg_right v (norm_nonneg (dyn c (i+1)))]
  apply le_of_mul_le_mul_left _ r
  linarith only [Q,(div_le_iff₀ y).mp Y]

public theorem coverage (s : InfiniteReturns c) (p : 0 < τ) (b : 0 < B) (w : 2 ≤ H₀)
    (d : 0 < δ) (a : 0 < A) (e : 0 < ε) (q : ℕ)
    (h : ∀ V₀ : ℝ, 0 < V₀ → ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B ∧ τ ≤ Contacts.gain c n ∧
      ¬Pressure c n q H₀ δ A ε V₀) :
    Ample c := by
  by_contra u
  obtain ⟨V₀,l,G⟩ := gain p b w d a e q
  obtain ⟨n,⟨L,J,T⟩,F⟩ := ((h V₀ l).and_eventually (G s u)).exists
  exact T (F L J)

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
