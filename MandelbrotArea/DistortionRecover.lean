module

public import MandelbrotArea.DistortionGrowth
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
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
# Eliminating the short-period exclusion at logarithmic depth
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

open MeasureTheory MeromorphicOn Real

variable {N k : ℕ}


/-- Stop the smaller parameter circle at the first shorter critical
return. If none obstructs the radius R, keep R itself. -/
public theorem stop_radius (p : 0 < R) (v : FirstHit a n) (q : m ≤ n) :
    ∃ r, 0 < r ∧ r ≤ R ∧ clear a r m ∧
      (r = R ∨ ∃ x i, i < m ∧ critical i x = 0 ∧ dist a x = r) := by
  classical
  let E := (Finset.range m).biUnion fun i ↦ CenterCount.params i 0
  by_cases h : clear a R m
  · exact ⟨R,p,le_rfl,h,.inl rfl⟩
  unfold clear at h
  push Not at h
  obtain ⟨x,y,i,t,e⟩ := h
  have w : x ∈ E := Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr t,param_iff.mpr e⟩
  obtain ⟨z,k,l⟩ := E.exists_min_image (dist a) ⟨x,w⟩
  obtain ⟨j,b,s⟩ := Finset.mem_biUnion.mp k
  have u := Finset.mem_range.mp b
  have g := param_iff.mp s
  have o : a ≠ z := fun h ↦ v.earlier _ (u.trans_le q) (h.symm ▸ g)
  refine ⟨dist a z,dist_pos.mpr o,(l x w).trans ?_,?_,.inr ⟨z,j,u,g,rfl⟩⟩
  · rw [dist_comm]; exact (mem_ball.mp y).le
  intro x y i t e
  have o := l x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr t,param_iff.mpr e⟩)
  rw [dist_comm a x] at o
  exact (mem_ball.mp y).not_ge o

public lemma spatial_dilate (a : ℂ) (m : ℕ) (t : 1 ≤ D) :
    spatial a m (D*r) ≤ D^(forest a m).card * spatial a m r := by
  unfold spatial
  rw [mul_left_comm (D^_),← Finset.prod_const,← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2^m)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ le_max_of_le_right (norm_nonneg _)) ?_
  intro z _
  refine max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans t)) ?_
  have j := le_max_right r ‖z‖
  exact j.trans (le_mul_of_one_le_left ((norm_nonneg _).trans j) t)

/-- An obstructing return of exact or smaller period supplies at least
one full power of the radius ratio for each of its repetitions. -/
public lemma stop_growth (a : ℂ) (p : 0 < R) (v : FirstHit a n) (q : m ≤ n)
    (e : m*k ≤ N) :
    ∃ r, 0 < r ∧ r ≤ R ∧ clear a r m ∧ (R/r)^k * capMean a r N ≤ capMean a R N := by
  obtain ⟨r,y,l,u,w⟩ := stop_radius p v q
  refine ⟨r,y,l,u,?_⟩
  rcases w with h|⟨x,i,s,t,g⟩
  · rw [h,div_self p.ne',one_pow,one_mul]
  exact cap_circuits y l t g.le ((Nat.mul_le_mul_right k s).trans e)

/-- No assumption about the location of shorter-period centers. The
restriction is instead on the number of preimages, 2^(m+1) - 2. -/
public theorem unrestricted (H : ↑components) (p : 0 < R)
    (w : m < period H) (q : m*(2^(m+1)-2) ≤ period H) :
    R*Periods.jac H * spatial (central H) m
      (probe (central H) (period H-1) (R*Periods.jac H)) ≤
      capMean (central H) R (period H+m) := by
  let a := (central H).val
  let J := Periods.jac H
  have j : 0 < J := jac_pos H
  let N := (forest a m).card
  have l : m ≤ period H-1 := by omega
  have n : N+2 = 2^(m+1) := forest_count (central_hit H) l
  have e : m * (N+1) ≤ period H + m := by
    rw [Nat.mul_succ,show N = 2^(m+1)-2 by omega]
    exact Nat.add_le_add q le_rfl
  obtain ⟨r,b,d,u,g⟩ := stop_growth a p (central_hit H) l e
  have h := mean_comparison H b w u
  have t := probe_pos (central_hit H) (mul_pos b j)
  rw [spatial_mean (central_hit H) l t] at h
  let D := R/r
  have z : 1 ≤ D := (one_le_div b).mpr d
  have v : R = D*r := (div_mul_cancel₀ R b.ne').symm
  have f : probe a (period H-1) (R*J) = D * probe a (period H-1) (r*J) := by
    unfold probe
    rw [v]
    ring
  change R*J * spatial a m (probe a (period H-1) (R*J)) ≤ _
  rw [f]
  refine (mul_le_mul_of_nonneg_left (spatial_dilate _ _ z) (mul_pos p j).le).trans ?_
  refine le_trans ?_ g
  change _ ≤ D^(N+1) * _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans z) _))
  change R * J * (D^N * _) ≤ D^(N+1) * (r * J * _)
  rw [pow_succ,v]
  exact le_of_eq (by ring)

end
end MandelbrotArea.Periods.Distortion
