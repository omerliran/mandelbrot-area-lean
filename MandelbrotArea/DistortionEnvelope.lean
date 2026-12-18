module

public import MandelbrotArea.DistortionFiber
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

/-!
# A test using the full dynamical preimage tree
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}

open Schottky

open LocalSize
variable {δ : ℝ}

variable {J : ℝ} {α : Type*}

open Susceptibility


/-- An algebraic expression for a geometric mean of the spatial
derivative. The circle in z is mapped by z ↦ a+z². -/
@[expose] public def spatial (a : ℂ) (m : ℕ) (r : ℝ) : ℝ :=
  2^m * ∏ z ∈ forest a m, max r ‖z‖

@[expose] public def probe (a : ℂ) (n : ℕ) (K : ℝ) :=
  K/(202752*π*‖dyn a n‖)

public lemma probe_pos (v : FirstHit a n) (p : 0 < K) : 0 < probe a n K := by
  have := norm_pos_iff.mpr v.regular
  unfold probe
  positivity

public lemma spatial_pos (a : ℂ) (m : ℕ) (p : 0 < r) : 0 < spatial a m r :=
  mul_pos (by positivity) (Finset.prod_pos (fun _ _ ↦ p.trans_le (le_max_left _ _)))

public lemma discount_point (v : FirstHit a n) (p : 0 < K) (z : ℂ) :
    max (probe a n K) ‖z‖ * min 1 (preCost a n z / K) = ‖z‖ := by
  have h := probe_pos v p
  have w := norm_pos_iff.mpr v.regular
  have e : preCost a n z / K = ‖z‖ / probe a n K := by
    unfold preCost probe
    field_simp
  rw [e]
  rcases le_total ‖z‖ (probe a n K) with s|s
  · rw [max_eq_left s,min_eq_right ((div_le_one h).mpr s),mul_div_cancel₀ _ h.ne']
  rw [max_eq_right s,min_eq_left ((one_le_div h).mpr s),mul_one]

public theorem discount (v : FirstHit a n) (l : m ≤ n) (p : 0 < K) :
    spatial a m (probe a n K) * (∏ z ∈ forest a m, min 1 (preCost a n z / K)) =
      ‖dyn a m‖ := by
  rw [spatial,mul_assoc,← Finset.prod_mul_distrib]
  simp_rw [discount_point v p]
  exact forest_norm v l

public lemma forest_assignment (a : ℂ) (m : ℕ) :
    ∃ i : ↥(forest a m) → ℕ, (∀ z, 0 < i z ∧ i z ≤ m) ∧
      ∀ z, (quad a)^[i z] z.val = 0 := by
  choose i l u r using fun z : ↥(forest a m) ↦ forest_iff.mp z.property
  exact ⟨i,fun z ↦ ⟨l z,u z⟩,r⟩

/-- Comparing two derivatives suffices. The spatial side is taken at
the one center a. Only the left side varies in the parameter. -/
public theorem spatial_bound (H : ↑components) (p : 0 < R) (w : m < period H)
    (u : clear (central H).val R m) (d : 0 < K)
    (s : ∀ x ∈ sphere (central H).val R, ‖dyn x (period H+m)‖ ≤
      K * spatial (central H).val m (probe (central H).val (period H-1) K)) :
    R*Periods.jac H ≤ K := by
  obtain ⟨i,l,r⟩ := forest_assignment (central H).val m
  have b := mul_pos d (spatial_pos (central H).val m (probe_pos (central_hit H) d))
  refine weighted_bound H p w u i Subtype.val
    (fun _ _ e ↦ Subtype.ext (congrArg Prod.snd e)) l r b.le s d ?_
  rw [mul_assoc]
  have t := discount (central_hit H) (show m ≤ period H-1 by omega) d
  rw [← Finset.prod_attach] at t
  exact le_of_eq (congrArg (K * ·) t)

end
end MandelbrotArea.Periods.Distortion
