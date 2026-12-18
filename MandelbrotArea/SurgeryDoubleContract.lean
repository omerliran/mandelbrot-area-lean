module

public import MandelbrotArea.SurgeryDoubleBound
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A return contracts on the disk needed at doubled depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


public lemma Step.square (s : Step A T α) : 10^30 ≤ T^2 := by
  linarith only [pow_le_pow_left₀ (by positivity) s.large 2]

public theorem contract (s : Step A T α) (p : 0 < R)
    (a : AnalyticOnNhd ℂ g (ball x (safe R/2)))
    (l : ∀ z ∈ ball x (safe R/2), g z ≠ 0)
    (u : ∀ z ∈ ball x (safe R/2), ‖g z‖ < cap (Real.exp (2*A)))
    (q : ‖g x‖ ≤ 1-α/2) (m : z ∈ ball x (R/T^2)) :
    ‖g z‖ ≤ 1 := by
  let t := 200000000/T^2
  have b := s.pos
  have d : 0 < t := by unfold t; positivity
  have f : t < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [s.square])
  have v : 1000*t*A < α := by
    unfold t
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [s.size,s.one]
  have w : R/T^2 = t*(safe R/2) := by
    unfold t safe
    field_simp
    ring
  have i := half_pos (safe_pos p)
  rw [w] at m
  have e := Terminal.harnack i d.le (by linarith only [f]) a l u (ball_subset_closedBall m)
  by_contra! h
  have k := Real.log_pos h
  have j := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (l _ (mem_ball_self i)))
  have K := mul_le_mul_of_nonneg_left (show Real.log ‖g x‖ ≤ -(α/2) by linarith only [j,q])
    (show 0 ≤ 1-t by linarith only [f])
  have o := mul_le_mul_of_nonneg_left (cap_log s.one) d.le
  linarith only [e,k,mul_pos d k,K,o,v,s.low,mul_lt_mul_of_pos_right f s.low]

public theorem stable (s : Step A T α) (d : Grid c p n A y w) (v : (quad c)^[n] p = p)
    (a : 0 < R) (r : dist y p ≤ A^2*R)
    (o : ∀ z ∈ ball p R, z ∉ Punctures.zeros c (2*n)) (u : ‖mulAt c p n‖ ≤ 1-α/2) :
    MapsTo ((quad c)^[n]) (ball p (R/T^2)) (ball p (R/T^2)) ∧
      ∀ z ∈ ball p (R/T^2), deriv ((quad c)^[n]) z ≠ 0 := by
  have b := s.pos
  have V (z) (l : z ∈ ball p R) : deriv ((quad c)^[n]) z ≠ 0 := by
    rw [(state _ _ _).2.deriv]
    exact regular (fun j h e ↦ o z l ⟨j,by omega,e⟩)
  have t : ball p (safe R/2) ⊆ ball p R := ball_subset_ball
    (by rw [safe]; linarith only [a])
  have j : ball p (R/T^2) ⊆ ball p R :=
    ball_subset_ball (div_le_self a.le (by linarith only [s.square]))
  refine ⟨?_,fun _ l ↦ V _ (j l)⟩
  have h (z) (l : z ∈ ball p (R/T^2)) : ‖deriv ((quad c)^[n]) z‖ ≤ 1 :=
    contract s a (fun z _ ↦ (iterate_entire _ _ z (mem_univ _)).deriv)
      (fun z hz ↦ V _ (t hz)) (fun z hz ↦ cap_bound s.one d v a r o hz)
      (by rw [(state _ _ _).2.deriv]; exact u) l
  intro z hz
  have f := (convex_ball p (R/T^2)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (state c z n).2.differentiableAt) h (mem_ball_self (by positivity)) hz
  rw [v,one_mul,← dist_eq_norm,← dist_eq_norm] at f
  exact mem_ball.mpr (f.trans_lt (mem_ball.mp hz))

end Double

end
end MandelbrotArea.Periods.Surgery
