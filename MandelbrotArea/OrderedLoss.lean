module

public import MandelbrotArea.ReturnTrail
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The loss crosses a whole annulus in time order

The disk shrinks only when the corresponding branch really contains
the critical value. The last step also handles failure of the distance
comparison on a regular pullback.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

variable {X : ℕ → ℂ}

public theorem across (p : 0 < R) (q : 0 < τ) (w : τ ≤ 1/8) (s : IsPreconnected S)
    (v : MapsTo ((quad c)^[n]) S (ball 0 R)) (x : Backward c X n) (m : X n ∈ S)
    (b : ¬AdmitsSplit c R τ n S) : ∃ r, Trail c R τ X (n+1) r ∧ r < 64*R := by
  obtain ⟨r,h,l|⟨a,g,d,e⟩⟩ := reached p w s v x m (fun A ↦ b (.inr A))
  · exact ⟨_,h.skip,l⟩
  have j := small_piece d a s v e
  have t : ¬∀ x ∈ S, ∀ z ∈ S, dist x c ≤ 2*dist z c + τ*R^2 :=
    fun L ↦ b (.inl ⟨⟨_,_,a,h.high,d,j⟩,L⟩)
  push Not at t
  obtain ⟨u,k,z,y,t⟩ := t
  have A : c ∈ g '' ball 0 (1/2) := by
    by_contra M
    have l (z) (r : z ∈ S) : 4*dist z (g 0) ≤ dist (g 0) c := by
      obtain ⟨a',b',rfl⟩ := j r
      exact outside_half d.ana d.inj M (mem_closedBall_zero_iff.mp b')
    linarith [l _ k,l _ y,dist_triangle u (g 0) c,dist_triangle (g 0) z c,dist_comm (g 0) z,
      mul_nonneg q.le (sq_nonneg R),dist_nonneg (x:=z) (y:=c)]
  have I : ball (0:ℂ) (1/2) ⊆ disk := ball_subset_ball (by norm_num)
  have D : Hit c R τ X n r := ⟨a,h.high,_,d,image_mono I A,j m,u,j k,
    by linarith [dist_nonneg (x:=z) (y:=c)]⟩
  refine ⟨_,h.drop D,?_⟩
  obtain ⟨f,o,u⟩ := A
  have J := center_eq d (I o)
  rw [u,← critical_eq] at J
  linarith [h.high,mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp o) d.pos]

public theorem ordered_loss :
    ∃ τ : ℝ, 0 < τ ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ X n r, Backward c X n ∧ Trail c R τ X (n+1) r ∧ r < 64*R := by
  obtain ⟨τ,q,w,h⟩ := failed_split
  refine ⟨τ,q,fun c a δ u ↦ ?_⟩
  obtain ⟨R,p,l,n,S,s,⟨x,m⟩,v,b⟩ := h c a δ u
  let X (i : ℕ) := (quad c)^[n-i] x
  have t : Backward c X n := by
    intro i y
    unfold X
    rw [show n-i = n-(i+1)+1 by omega,iterate_succ_apply']
  have e : X n ∈ S := by simp [X,m]
  obtain ⟨r,j,k⟩ := across p q w s v t e b
  exact ⟨R,p,l,X,n,r,t,j,k⟩

end
end MandelbrotArea.Periods.Renorm.Contraction
