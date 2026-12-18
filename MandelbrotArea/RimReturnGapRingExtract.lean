module

public import MandelbrotArea.RimReturnGapRingInject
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
# The first root inside a parameter-independent annular gap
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
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

/-- A single empty annulus for every depth below the cutoff. -/
@[expose] public def GapAt (c : ℂ) (n : ℕ) (T d : ℝ) :=
  ∀ i < n, ∀ z, (quad c)^[i] z = 0 → T * dist z c < d ∨ T*d < dist z c

public lemma GapAt.weaken (h : GapAt c n T d) (p : 0 < d) (u : B ≤ T) : GapAt c n B d := by
  intro i l z y
  rcases h _ l _ y with a|a
  · exact .inl ((mul_le_mul_of_nonneg_right u dist_nonneg).trans_lt a)
  exact .inr ((mul_le_mul_of_nonneg_right u p.le).trans_lt a)

public theorem extraction :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n : ℕ} {d B : ℝ}, 32 ≤ B → 0 < d →
      GapAt c n (C*B) d →
      (∀ i < n, ∀ z, (quad c)^[i] z = 0 → C*B*d < dist z c) ∨
      ∃ q < n, Rescaling.Branch c n q B d := by
  classical
  obtain ⟨K,b,F⟩ := injective
  have _k := one_pos.trans_le b
  refine ⟨2*K,by linarith only [b],?_⟩
  intro c n d B v p h
  let T := 2*K*B
  have E : 0 < B := by linarith only [v]
  have W : B ≤ K*B := le_mul_of_one_le_left E.le b
  have J : B ≤ T := by unfold T;linarith only [E,W]
  change GapAt c n T d at h
  by_cases Q : ∃ q, q < n ∧ ∃ y, (quad c)^[q] y = 0 ∧ dist y c ≤ T*d
  · right
    let q := Nat.find Q
    obtain ⟨l,y,z,t⟩ := Nat.find_spec Q
    change q < n at l
    change (quad c)^[q] y = 0 at z
    let R := K*B*d
    have L : T*d = 2*R := by unfold T R;ring
    have r : 32*d ≤ R := mul_le_mul_of_nonneg_right (v.trans W) p.le
    have R₀ : 0 < R := by linarith only [p,r]
    have A (i) (u : i ≤ q) (x) (e : (quad c)^[i] x = 0) (m : dist x c ≤ T*d) :
        B*dist x c < d ∧ dist x c ≤ R/2 := by
      have D := (mul_le_mul_of_nonneg_right J dist_nonneg).trans_lt
        ((h _ (u.trans_lt l) _ e).resolve_right m.not_gt)
      exact ⟨D,by linarith only [p,r,D,mul_le_mul_of_nonneg_right v (dist_nonneg (x:=x) (y:=c))]⟩
    obtain ⟨U,V⟩ := A q le_rfl y z t
    have X : Empty c q R := by
      refine ⟨R₀,⟨y,mem_closedBall.mpr (by linarith only [R₀,V]),z⟩,?_,?_⟩
      · intro i w x e f
        exact Nat.find_min Q w ⟨w.trans l,x,f,by rw [L];exact (mem_ball.mp e).le⟩
      intro x e f
      exact (A _ le_rfl x f (by rw [L];exact (mem_ball.mp e).le)).2
    refine ⟨q,l,p,v,l,?_,y,z,U⟩
    rw [show B*d=R/K by unfold R; field_simp]
    exact F X
  left
  exact fun i l z e ↦ lt_of_not_ge fun t ↦ Q ⟨i,l,z,e,t⟩

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
