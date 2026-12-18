module

public import MandelbrotArea.RimReturnGapTimeBins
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
# Interchange of early visits and short gaps at a common scale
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

@[expose] public def Last (c : ℂ) (n m : ℕ) (T : ℝ) :=
  ∃ i < n, m*(n-i) < n+1 ∧ ‖critical i c‖ ≤ T*‖critical n c‖

@[expose] public def Neighbors (c : ℂ) (n m : ℕ) (T : ℝ) :=
  ∃ i j : ℕ, i < j ∧ j ≤ n ∧ m*(j-i) < n+1 ∧
    ‖critical i c‖ ≤ T*‖critical n c‖ ∧ ‖critical j c‖ ≤ T*‖critical n c‖

public lemma Last.neighbors (h : Last c n m T) (t : 1 ≤ T) : Neighbors c n m T := by
  obtain ⟨i,u,v,w⟩ := h
  exact ⟨i,n,u,le_rfl,v,w,le_mul_of_one_le_left (norm_nonneg _) t⟩

public lemma Neighbors.mono (h : Neighbors c n m T) (v : q ≤ m) : Neighbors c n q T := by
  obtain ⟨i,j,u,e,x,y⟩ := h
  exact ⟨i,j,u,e,(Nat.mul_le_mul_right _ v).trans_lt x,y⟩

public theorem forward (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ} {n m : ℕ}, c ∉ attracting →
      Shielded c n B → 0 < m → Early c n m T → Last c n m L := by
  obtain ⟨L,l,H⟩ := ProjectionRate.one b t
  refine ⟨L,l,?_⟩
  rintro c n m s a p ⟨i,h,x⟩
  have y : i+1 < n+1 := (Nat.le_mul_of_pos_left _ p).trans_lt h
  obtain ⟨j,q,u,v⟩ := H s a (by omega : i < n) x
  exact ⟨j,q,(Nat.mul_le_mul_left m u).trans_lt h,v⟩

public lemma low (s : c ∉ attracting) (l : i ≤ n)
    (y : ‖critical i c‖ ≤ T*‖critical n c‖) (p : 0 < q)
    (u : 4096*(q:ℝ)^3*‖dyn c (i+1)‖ < 1) : Early c n q (16*T) := by
  obtain ⟨j,d,e⟩ := LocalCubic.fraction (no_short_of_out s _) p u
  exact ⟨j,d.trans_le (Nat.succ_le_succ l),by linarith only [e,y]⟩

public theorem backward (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < q) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ} {n m : ℕ}, c ∉ attracting →
      Shielded c n B → Neighbors c n m T → Early c n q (16*T) ∨ Early c n m L := by
  have Y : 0 < 4096*(q:ℝ)^3 := by positivity
  obtain ⟨R,d,H⟩ := TimeGap.scale b t (one_div_pos.mpr Y)
  refine ⟨R+T,by linarith only [d,t],?_⟩
  rintro c n m s a ⟨i,j,u,l,w,x,y⟩
  rcases lt_or_ge (4096*(q:ℝ)^3*‖dyn c (i+1)‖) 1 with e|e
  · exact Or.inl (low s (u.le.trans l) x p e)
  obtain ⟨h,o,G,v,z⟩ := H s a u l x y ((div_le_iff₀' Y).mpr e)
  refine Or.inr ⟨h,(Nat.mul_le_mul_left m o).trans_lt w,?_⟩
  have C := z.interior
  rw [dist_eq_norm] at C
  linarith only [norm_le_norm_sub_add (critical h c) (critical j c),C,y]

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
