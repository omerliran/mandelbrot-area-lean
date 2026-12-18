module

public import MandelbrotArea.SurgeryHorizonAnchor
public import MandelbrotArea.OmittedTransfer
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
# Transport of distance ratios away from critical parameter relations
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

public lemma transport (p : 0 < R) (b : 1 ≤ B)
    (u : AnalyticOnNhd ℂ f (ball c R)) (v : AnalyticOnNhd ℂ g (ball c R))
    (l : ∀ t ∈ ball c R, f t ≠ t) (e : ∀ t ∈ ball c R, g t ≠ t)
    (j : ∀ t ∈ ball c R, f t ≠ g t) (h : dist (f c) c ≤ B*dist (g c) c)
    (q : x ∈ ball c (safe R)) :
    dist (f x) x ≤ 3*B^2*dist (g x) x := by
  have d (z) (a : z ∈ ball c R) := sub_ne_zero.mpr (e z a)
  have m := omitted_bound
    ((u.fun_sub analyticOnNhd_id).div (v.fun_sub analyticOnNhd_id) d) p
    (fun z a ↦ div_ne_zero (sub_ne_zero.mpr (l z a)) (d z a))
    (fun z a r ↦ j z a (sub_left_inj.mp ((div_eq_one_iff_eq (d z a)).mp r))) b
    (by rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (d _ (mem_ball_self p))),
          ← dist_eq_norm,← dist_eq_norm]; exact h) q
  rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr (d _ (safe_sub p q))),
    ← dist_eq_norm,← dist_eq_norm] at m

public lemma precritical (p : 0 < R) (b : 1 ≤ B) (s : Schottky.clear c R k)
    (i₀ : i < k) (j₀ : j < k) (u : Schottky.Pull c R i f) (v : Schottky.Pull c R j g)
    (h : dist (f c) c ≤ B*dist (g c) c) (q : x ∈ ball c (safe R)) :
    dist (f x) x ≤ 3*B^2*dist (g x) x := by
  by_cases e : f c = g c
  · rw [(Punctures.agreement s (mem_ball_self p) i₀.le j₀.le u v e).2 (safe_sub p q)]
    exact le_mul_of_one_le_left dist_nonneg (by nlinarith)
  exact transport p b u.ana v.ana (u.ne s i₀) (v.ne s j₀)
    (u.distinct v s i₀.le j₀.le p e) h q

public lemma return_ne (v : 0 < m) (t : m ≤ k) (s : ∀ i < k, critical i c ≠ 0) :
    critical m c ≠ c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  intro e
  rw [critical_eq,iterate_succ_apply',quad,add_eq_right,sq_eq_zero_iff,← critical_eq] at e
  exact s _ t e

public lemma orbit (p : 0 < R) (b : 1 ≤ B) (s : Schottky.clear c R k)
    (v : 0 < m) (e : n+m < k) (u : Schottky.Pull c R n f)
    (h : dist (critical m c) c ≤ B*dist (f c) c) (q : x ∈ ball c (safe R)) :
    dist (critical m x) x ≤ 3*B^2*dist (f x) x := by
  refine transport p b (fun _ _ ↦ (critical_entire _).analyticAt _) u.ana
    (fun t ht ↦ return_ne v (by omega) (s t ht)) (u.ne s (by omega)) ?_ h q
  intro z hz j
  apply s z hz _ e
  rw [critical_eq,iterate_add_apply,← critical_eq,j,u.ends _ hz]

end Horizon

end
end MandelbrotArea.Periods.Surgery
