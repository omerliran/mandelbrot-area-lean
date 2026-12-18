module

public import MandelbrotArea.FoldAllowance
public import MandelbrotArea.BlochDisk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Affine approximation of many logarithms on one disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- The slopes measured in the new coordinate. -/
@[expose] public def slope (L : ℕ → ℂ → ℂ) (i : ℕ) : ℝ := ‖deriv (L i) 0‖

public lemma slope_nonneg (L : ℕ → ℂ → ℂ) (i : ℕ) : 0 ≤ slope L i := norm_nonneg _

/-- Simultaneous logarithms through time n-1 after the affine change
z ↦ w + v z. The last iterate, which may have zeros, is excluded. -/
public structure Window (c : ℂ) (n : ℕ) (w v : ℂ) (L : ℕ → ℂ → ℂ) (R ε : ℝ) : Prop where
  radius : 0 < R
  error : 0 < ε
  scale : v ≠ 0
  free : ∀ i < n, (quad c)^[i] w ≠ 0
  regular : ∀ i < n, AnalyticOnNhd ℂ (L i) (ball 0 R)
  start : ∀ i < n, L i 0 = 0
  repr : ∀ i < n, ∀ z ∈ ball 0 R,
    (quad c)^[i] (w + v*z) = (quad c)^[i] w * Complex.exp (L i z)
  small : ∀ i < n, slope L i ≤ 1
  peak : ∃ i < n, slope L i = 1
  flat : ∀ i < n, ∀ z ∈ ball 0 R, ‖deriv (L i) z - deriv (L i) 0‖ ≤ ε

public lemma no_period (e : Complex.exp x = 1) (h : ‖x‖ < 2*π) : x = 0 := by
  obtain ⟨k,rfl⟩ := Complex.exp_eq_one_iff.mp e
  by_cases b : k = 0
  · simp [b]
  have d : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs b
  rw [norm_mul,Complex.norm_intCast,norm_mul,Complex.norm_I,mul_one,norm_mul,
    Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at h
  exact False.elim (h.not_ge (le_mul_of_one_le_left (by positivity) d))

public lemma no_opposite (h : ‖x-y‖ < π) :
    Complex.exp x ≠ -Complex.exp y := by
  intro p
  have u : Complex.exp (x-y) = -1 := by
    rw [Complex.exp_sub,p,neg_div,div_self (Complex.exp_ne_zero _)]
  have t : Complex.exp (2*(x-y)) = 1 := by
    rw [two_mul,Complex.exp_add,u]
    norm_num
  have o := no_period t (by rw [norm_mul,Complex.norm_two]; linarith)
  rw [(mul_eq_zero.mp o).resolve_left (by norm_num),Complex.exp_zero] at u
  norm_num at u

namespace Window
variable (h : Window c n w v L R ε)
include h

public lemma affine (l : i < n) (b : z ∈ ball 0 R) :
    ‖L i z - deriv (L i) 0*z‖ ≤ ε*‖z‖ := by
  let F := fun t ↦ L i t - deriv (L i) 0*t
  have d (t) (s : t ∈ ball 0 R) : HasDerivAt F (deriv (L i) t-deriv (L i) 0) t := by
    simpa using ((h.regular i l t s).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' t).const_mul (deriv (L i) 0)))
  have q := (convex_ball (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun t s ↦ (d t s).differentiableAt) (fun t s ↦ (d t s).deriv ▸ h.flat i l t s)
    (mem_ball_self h.radius) b
  simpa [F,h.start i l] using q

public lemma proximity (l : i < n) (b : z ∈ ball 0 R) :
    |‖L i z‖ - slope L i * ‖z‖| ≤ ε*‖z‖ := by
  rw [slope,← norm_mul]
  exact (abs_norm_sub_norm_le _ _).trans (h.affine l b)

public lemma lift (l : i < n) (k : 2*ε ≤ slope L i) (b : ‖t‖ < R*slope L i/4) :
    ∃ z ∈ ball 0 R, L i z = t := by
  have u : InjOn (L i) (ball 0 R) :=
    Schottky.injective (h.regular i l) (by
      change 0 < slope L i
      linarith only [k,h.error]) (fun z a ↦ (h.flat i l z a).trans (by
      change ε ≤ slope L i/2
      linarith only [k]))
  exact koebe_quarter' (h.regular i l) u (show t ∈ ball (L i 0) _ by
    rw [h.start i l,mem_ball_zero_iff]; exact b)

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
