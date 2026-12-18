module

public import MandelbrotArea.OrbitInverse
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
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Univalent pullback through an approximate first return, without any multiplier hypothesis
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Visits.Punctures.Preimages Univalent.Punctured
namespace Clearance

/-- The endpoint need only land close to zero. The same orbit starts
near the critical value. The intermediate points stay well outside. -/
public structure Approach (c x : ℂ) (n : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  start : dist x c ≤ 10^6 * R^2
  far : ∀ i < n, 10^60 * R ≤ ‖(quad c)^[i] x‖
  finish : ‖(quad c)^[n] x‖ < R

namespace Approach
variable (h : Approach c x n R)
include h

public lemma misses (l : i < n) (u : Chart c R i f g) : x ∉ g '' disk := by
  rintro ⟨w,m,e⟩
  have d := mem_ball_zero_iff.mp (u.bound m)
  rw [← u.solves _ m,e] at d
  linarith only [h.pos,d,h.far _ l]

public lemma gap (l : i < n) : 10^120 * R^2 ≤ dist ((quad c)^[n-i] x) c := by
  obtain ⟨j,d⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  rw [d,iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  have p := h.pos
  linarith only [pow_le_pow_left₀ (by positivity) (h.far j (by omega)) 2]

public lemma rim (l : i < n) (u : Chart c R i f g) (q : ‖z‖ ≤ 1/64)
    (e : g z = (quad c)^[n-i] x) (m : v ∈ disk) (y : g v = c) :
    1-‖v‖ ≤ (1/10^25)^2 := by
  by_contra! b
  have d := one_loss u.source.ana u.source.inj q m
  rw [e,y] at d
  have a : (1/10^25)^2 * (10^120 * R^2) ≤ 3 * ‖deriv g v‖ :=
    (mul_le_mul b.le (h.gap l) (by positivity) (by linarith)).trans d
  let r := (1-‖v‖)/2
  have s : ball v r ⊆ disk :=
    ball_subset_ball' (by rw [dist_zero_right]; unfold r; linarith only [b])
  have k : dist x c < r * ‖deriv g v‖/4 := by
    unfold r
    linarith only [h.start,a,mul_le_mul_of_nonneg_right b.le (norm_nonneg (deriv g v)),
      sq_pos_of_pos h.pos]
  rw [← y] at k
  exact h.misses l u (image_mono s (koebe_quarter' (u.source.ana.mono s)
    (u.source.inj.mono s) (mem_ball.mpr k)))

public lemma away (l : i < n) (u : Chart c R i f g) (q : ‖z‖ ≤ 1/64)
    (e : g z = (quad c)^[n-i] x) : Away c R i (g 0) := by
  intro j b
  have w : 0 ∉ images c g j '' ball 0 (1/2) := by
    rintro ⟨y,m,k⟩
    exact u.noncritical b ⟨y,ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) m,rfl⟩ k
  have d := outside_half (u.string.hol _ b.le) (u.string.inj _ b.le) w q
  have a := dist_triangle (images c g j z) (images c g j 0) 0
  rw [dist_zero_right] at d
  rw [dist_zero_right,dist_zero_right] at a
  have r : 10^60*R ≤ ‖images c g j z‖ := by
    rw [images,comp_apply,e,← iterate_add_apply]
    exact h.far _ (by omega)
  change 1024*R ≤ ‖images c g j 0‖
  linarith only [h.pos,d,a,r]

end Approach

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
