module

public import MandelbrotArea.FirstEncounter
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
# Comparison at every depth near a return to zero

Up to the additive term τR², distances to the critical value
are comparable on every connected preimage of B(0,R). Only the
last univalent segment needs a distortion estimate.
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

@[expose] public def AdmitsSplit (c : ℂ) (R τ : ℝ) (n : ℕ) (S : Set ℂ) :=
  RegularPart c R n S ∧
      (∀ x ∈ S, ∀ z ∈ S, dist x c ≤ 2*dist z c + τ*R^2) ∨ Split c R n S

public structure Small (c : ℂ) (τ δ : ℝ) : Prop where
  returns : InfiniteReturns c
  tau : 0 < τ
  small : τ ≤ 1/8
  scale : 0 < δ
  split : ∀ {R}, 0 < R → R ≤ δ → ∀ {n S}, IsPreconnected S → S.Nonempty →
    MapsTo ((quad c)^[n]) S (ball 0 R) → AdmitsSplit c R τ n S

public theorem of_light (s : InfiniteReturns c) (a : 0 < L) (q : 0 < τ) (d : τ ≤ 1/8)
    (y : 49152 < L*τ) (u : 0 < δ) (b : Light c L (128*δ)) : Small c τ δ := by
  refine ⟨s,q,d,u,?_⟩
  intro R p l n S k w t
  obtain ⟨F,h⟩ := schedule b a p (by linarith)
  rcases h.first s a y d k w t with ⟨g,G,M⟩|d
  · have u := small_piece G (h.low _) k t M
    refine .inl ⟨⟨_,_,h.low _,h.high _,G,u⟩,fun x hx z hz ↦ ?_⟩
    by_cases m : c ∈ g '' ball 0 (1/2)
    · have v : ‖critical n c‖ ≤ F (n+1) := by
        obtain ⟨f,d,e⟩ := m
        have j := center_eq G (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) d)
        rw [e,← critical_eq] at j
        linarith [mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp d).le G.pos.le,
          h.high n,h.low (n+1)]
      have d : c ∈ g '' disk := image_mono (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)) m
      have r := mem_ball.mp (h.encounter s a y G d v (u hx))
      linarith [dist_nonneg (x:=z) (y:=c)]
    have j (z) (t : z ∈ S) : 4*dist z (g 0) ≤ dist (g 0) c := by
      obtain ⟨a',b',rfl⟩ := u t
      exact outside_half G.ana G.inj m (mem_closedBall_zero_iff.mp b')
    linarith [j _ hx,j _ hz,dist_triangle x (g 0) c,dist_triangle (g 0) z c,dist_comm (g 0) z,
      mul_nonneg q.le (sq_nonneg R),dist_nonneg (x:=z) (y:=c)]
  exact .inr d

namespace Small
variable (s : Small c τ δ)
include s

public theorem compare (p : 0 < R) (l : R ≤ δ) (k : IsPreconnected S)
    (t : MapsTo ((quad c)^[n]) S (ball 0 R))
    (m : x ∈ S) (b : z ∈ S) : dist x c ≤ 2*dist z c + τ*R^2 := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    rcases s.split p l k ⟨x,m⟩ t with ⟨_,d⟩|⟨j,_,e,w,_⟩
    · exact d _ m _ b
    have f := ih j (by omega) (half_pos p) ((half_lt_self p).le.trans l) w
    linarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (half_pos p).le (half_lt_self p).le 2) s.tau.le]

public theorem contract (p : 0 < R) (l : R ≤ δ) (k : IsPreconnected S)
    (t : MapsTo ((quad c)^[n]) S (ball 0 R)) (m : c ∈ S) :
    S ⊆ closedBall c (τ*R^2) := by
  intro z j
  exact mem_closedBall.mpr (by simpa using s.compare p l k t j m)

end Small

end
end MandelbrotArea.Periods.Renorm.Contraction
