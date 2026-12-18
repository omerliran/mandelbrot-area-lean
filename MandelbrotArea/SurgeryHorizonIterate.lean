module

public import MandelbrotArea.SurgeryHorizonSpeed
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Precritical clearance bounds spatial derivatives on a parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

public theorem iterate_bound (d : y ≠ c) (u : (quad c)^[n] y = 0)
    (v : 0 < m) (b : 1 ≤ B) (t : dist (critical m c) c ≤ B * dist y c)
    (l : ∀ j ≤ n+m, ∀ x : ℂ, (quad c)^[j] x = 0 → dist y c ≤ B*dist x c) :
    ‖dyn c m‖ ≤ 13728*B^3 := by
  have y₀ := dist_pos.mpr d
  have p := one_pos.trans_le b
  let R := dist y c / B
  have a (z) (h : z ∈ ball c R) (j : ℕ) (e : j ≤ n+m) : (quad c)^[j] z ≠ 0 := by
    have s := (lt_div_iff₀' p).mp (mem_ball.mp h)
    exact fun k ↦ s.not_ge (l j e z k)
  have k (z) (h : z ∈ ball c R) : (quad c)^[m] z ≠ c := by
    intro x
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
    rw [iterate_succ_apply',quad,add_eq_right,sq_eq_zero_iff] at x
    exact a z h i (by omega) x
  have e (z) (h : z ∈ ball c R) : (quad c)^[m] z ≠ y := by
    intro x
    apply a z h (n+m) le_rfl
    rw [iterate_add_apply,x,u]
  rw [critical_eq] at t
  have w := relative_speed (fun z _ ↦ iterate_entire c m z (mem_univ _))
    (div_pos y₀ p) k e d b t
  rw [(state c c m).2.deriv,div_mul_eq_mul_div,div_le_iff₀ p] at w
  apply le_of_mul_le_mul_left _ y₀
  unfold dyn
  linarith only [w]

public theorem uniform (a : Anchor c y n m B) (v : 0 < m) (b : 1 ≤ B)
    (p : 0 < R) (s : Schottky.clear c R (n+m+1)) (q : x ∈ ball c (safe R)) :
    ‖dyn x m‖ ≤ 13728*(3*B^2)^3 := by
  have j : n < n+m+1 := by omega
  have z := safe_sub p q
  obtain ⟨f,u,e⟩ := Punctures.extend s (mem_ball_self p) j.le a.ends
  have h := orbit p b s v (by omega : n+m < n+m+1) u (by rw [e]; exact a.returns) q
  apply iterate_bound (u.ne s j x z) (u.ends _ z) v (by nlinarith only [b]) h
  intro i w t l
  have r : i < n+m+1 := Nat.lt_succ_of_le w
  obtain ⟨g,d,k⟩ := Punctures.extend s z r.le l
  rw [← k]
  apply precritical p b s j r u d _ q
  rw [e]
  exact a.lower _ _ (d.ends c (mem_ball_self p))

end Horizon

end
end MandelbrotArea.Periods.Surgery
