module

public import MandelbrotArea.SurgeryLayerBall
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
# Simultaneous concentration obstruction at every sufficiently late derivative record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}


public theorem nearby (s : c ∉ attracting) (a : 1 ≤ C) (f : ¬Ample c) (m : 0 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, Low c C n → ∀ r R, Wide c C n r R → 2*r ≤ δ →
      ∀ H : ↑components, period H ≤ n → dist c (central H).val ≤ 2*r →
        A * ballMass n H r A < size c n R := by
  obtain ⟨δ,p,e⟩ := Terminal.cost_near f s (mul_pos (one_pos.trans_le a) (Real.exp_pos (3*A)))
  refine ⟨δ,p,fun n l r R u w H t v ↦ lt_of_not_ge fun b ↦ ?_⟩
  exact (e H (by rw [mem_closedBall,dist_comm]; exact v.trans w)).not_ge (u.contact s a l v t m b)

public theorem obstruction (s : c ∉ attracting) (a : 1 ≤ C) (f : ¬Ample c) (m : 0 ≤ A) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
      ∀ R, Wide c C n (dist c (central H).val) R →
        A * ballMass n H (dist c (central H).val) A < size c n R := by
  by_contra! w
  apply f (Cluster.nearest_coverage s (mul_pos (one_pos.trans_le a) (Real.exp_pos (3*A))) _)
  apply w.mono
  rintro n ⟨l,H,t,R,u,b⟩
  exact ⟨H,t,u.contact s a l (by linarith only [center_dist_pos s H]) t.1 m b⟩

public theorem automatic (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (v : 10^36 * dist c (central H).val ≤ R)
    (k : 10^18 * dist c (central H).val * Real.log (((n:ℝ)+1)^3*C) ≤ R*times n H) :
    Wide c C n (dist c (central H).val) R := by
  have p := center_dist_pos s H
  have q : H ∈ Double.nearby c n 4 R := Circuit.mem_near.mpr ⟨h.1,by linarith only [v,p]⟩
  have z : times n H ≤ size c n R :=
    Finset.single_le_sum (f:=times n) (fun G _ ↦ times_nonneg n G) q
  exact ⟨p,h.2,v,(times_one h.1).trans z,k.trans (mul_le_mul_of_nonneg_left z
    (by linarith only [v,p]))⟩

end Layer

end
end MandelbrotArea.Periods.Surgery
