module

public import MandelbrotArea.SurgeryShieldWitness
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
# Moving the marked points relative to a later critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


@[expose] public def mark (i : ℕ) (c : ℂ) := (quad c)^[i] 0

public lemma analytic (i : ℕ) : AnalyticOnNhd ℂ (mark i) (ball c R) :=
  (Terminal.point_analytic i).mono (subset_univ _)

public lemma forward (i m : ℕ) (c : ℂ) : (quad c)^[m] (mark i c) = mark (i+m) c := by
  rw [mark,mark,← iterate_add_apply,Nat.add_comm]

public lemma separated (s : Schottky.clear c R n) (t : x ∈ ball c R)
    (p : 0 < i) (u : i+j ≤ n) (h : (quad x)^[j] y = 0) : mark i x ≠ y := by
  intro e
  have v := forward i j x
  rw [e,h,mark,show i+j = i+j-1+1 by omega,zero_start] at v
  exact s x t _ (by omega : i+j-1 < n) v.symm

public lemma transport (p : 0 < R) (b : 1 ≤ B)
    (u : AnalyticOnNhd ℂ f (ball c R)) (v : AnalyticOnNhd ℂ g (ball c R))
    (k : AnalyticOnNhd ℂ φ (ball c R))
    (l : ∀ t ∈ ball c R, f t ≠ φ t) (e : ∀ t ∈ ball c R, g t ≠ φ t)
    (j : ∀ t ∈ ball c R, f t ≠ g t)
    (h : dist (f c) (φ c) ≤ B*dist (g c) (φ c)) (q : x ∈ ball c (safe R)) :
    dist (f x) (φ x) ≤ 3*B^2*dist (g x) (φ x) := by
  have d (z) (a : z ∈ ball c R) := sub_ne_zero.mpr (e z a)
  have m := omitted_bound ((u.fun_sub k).div (v.fun_sub k) d) p
    (fun z a ↦ div_ne_zero (sub_ne_zero.mpr (l z a)) (d z a))
    (fun z a r ↦ j z a (sub_left_inj.mp ((div_eq_one_iff_eq (d z a)).mp r))) b
    (by rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (d _ (mem_ball_self p))),
          ← dist_eq_norm,← dist_eq_norm]; exact h) q
  rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr (d _ (safe_sub p q))),
    ← dist_eq_norm,← dist_eq_norm] at m

public lemma shift_source (p : 0 < R) (b : 1 ≤ B) (s : Schottky.clear c R n)
    (t : 0 < i) (j₀ : i+j ≤ n) (k₀ : i+k ≤ n)
    (u : Schottky.Pull c R j f) (v : Schottky.Pull c R k g)
    (h : dist (f c) (mark i c) ≤ B*dist (g c) (mark i c)) (q : x ∈ ball c (safe R)) :
    dist (f x) (mark i x) ≤ 3*B^2*dist (g x) (mark i x) := by
  have J : j ≤ n := by omega
  have K : k ≤ n := by omega
  by_cases e : f c = g c
  · rw [(Punctures.agreement s (mem_ball_self p) J K u v e).2 (safe_sub p q)]
    exact le_mul_of_one_le_left dist_nonneg (by nlinarith)
  exact transport p b u.ana v.ana (analytic _)
    (fun _ l ↦ (separated s l t j₀ (u.ends _ l)).symm)
    (fun _ l ↦ (separated s l t k₀ (v.ends _ l)).symm)
    (u.distinct v s J K p e) h q

end Shield

end
end MandelbrotArea.Periods.Surgery
