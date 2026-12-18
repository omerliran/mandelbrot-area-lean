module

public import MandelbrotArea.RimReturnGapTimeEquivalent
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
# Simultaneous terminal inverse branches on every short visit interval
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

@[expose] public def Free (c : ℂ) (n m : ℕ) (T : ℝ) :=
  ∀ i j : ℕ, i ≤ j → m*(j-i) < n+1 →
    ‖critical j c‖ ≤ T*‖critical n c‖ →
    Backward.Inverse c (critical j c) (critical i c) (j-i) (T*‖critical n c‖)

public lemma free (s : c ∉ attracting) (t : 0 < T) (h : ¬Early c n m (2*T)) :
    Free c n m T := by
  intro i j u e y
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  by_contra k
  have X : ¬Backward.Inverse c (critical j c) (critical (j-(j-i)) c) (j-i)
      (T*‖critical n c‖) := by rwa [Nat.sub_sub_self u]
  obtain ⟨a,v,g,x,z⟩ := ContactsAtScale.first (mul_pos t p) (Nat.sub_le j i) X
  apply h
  refine ⟨a,(Nat.mul_le_mul_left m v).trans_lt e,?_⟩
  have C := z.interior
  rw [dist_eq_norm] at C
  linarith only [norm_le_norm_sub_add (critical a c) (critical j c),C,y]

public lemma blocked (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ} {n m : ℕ}, c ∉ attracting →
      Shielded c n B → 0 < m → Early c n m T →
      ∃ i ≤ n, m*(n-i) < n+1 ∧
        ¬Backward.Inverse c (critical n c) (critical i c) (n-i) (L*‖critical n c‖) := by
  obtain ⟨A,a,H⟩ := ContactsAtScale.disk_bound b t
  refine ⟨A+1,by linarith only [a],?_⟩
  rintro c n m s h y ⟨j,u,v⟩
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have D : j+1 ≤ n := Nat.le_of_lt_succ ((Nat.le_mul_of_pos_left _ y).trans_lt u)
  refine ⟨n-(j+1),Nat.sub_le _ _,by rwa [Nat.sub_sub_self D],?_⟩
  intro f
  have J := H s h (i:=n-(j+1)) (by omega : j < n-(n-(j+1))) v f
  linarith only [J,p]

@[expose] public def Expandable (P : ℕ → Prop) (c : ℂ) (B : ℝ) :=
  ∀ T : ℝ, 1 ≤ T → ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, P n → Shielded c n B →
    ∀ i ≤ n, m*(n-i) < n+1 →
      Backward.Inverse c (critical n c) (critical i c) (n-i) (T*‖critical n c‖)

variable {P : ℕ → Prop}

public theorem branches (s : c ∉ attracting) (b : 1 ≤ B) :
    ¬Often P c B Early ↔ Expandable P c B := by
  constructor
  · intro h T t
    obtain ⟨m,q,e⟩ : ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop,
        ¬(P n ∧ Shielded c n B ∧ Early c n m (2*T)) := by
      by_contra! w
      apply h
      refine ⟨2*T,by linarith only [t],?_⟩
      intro m p
      simpa only [not_eventually,not_not] using w m p
    refine ⟨m,q,?_⟩
    filter_upwards [e] with n w
    intro v a i u r
    exact free s (one_pos.trans_le t) (fun k ↦ w ⟨v,a,k⟩) i n u r
      (le_mul_of_one_le_left (norm_nonneg _) t)
  rintro F ⟨T,t,H⟩
  obtain ⟨L,l,U⟩ := blocked b t
  obtain ⟨m,q,X⟩ := F L l
  obtain ⟨n,⟨v,h,y⟩,w⟩ := ((H m q).and_eventually X).exists
  obtain ⟨i,u,e,k⟩ := U s h q y
  exact k (w v h i u e)

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
