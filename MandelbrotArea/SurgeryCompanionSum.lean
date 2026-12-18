module

public import MandelbrotArea.SurgeryCompanionCore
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
# The multiplicity-weighted logarithmic deficit from all close companions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Companion

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α : ℝ}


public lemma sum (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (w : A ≤ dist c (central H).val * jac H) :
    ∑ G ∈ (core H A).erase H, Layer.term c n H G ≤
      times n H * copies H A * (Real.log A - Real.log (dist c (central H).val * jac H)) := by
  rw [copies,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro G t
  obtain ⟨e,j⟩ := Finset.mem_erase.mp t
  obtain ⟨l,r⟩ := Circuit.mem_near.mp j
  exact pressure s h e l (by rw [dist_comm]; exact (le_div_iff₀ (jac_pos H)).mp r) w

public theorem bound (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (b : 1 ≤ C) (l : Low c C n) (a : 1 ≤ A)
    (t : dist c (central H).val ≤ R) (w : A ≤ dist c (central H).val * jac H) :
    times n H * (1+copies H A) * (Real.log (dist c (central H).val * jac H) - Real.log A) ≤
      Real.log C + Layer.remainder c C n R H (core H A) := by
  have e := Energy.split_sum (sub h t w) (self H a) _ (Layer.term_le s n H)
  have u := Layer.signed s b l h.1 t
  rw [Layer.sum] at u
  rw [Layer.remainder]
  linarith only [e,u,sum s h w,mul_nonneg (times_nonneg n H) (Real.log_nonneg a)]

end Companion

end
end MandelbrotArea.Periods.Surgery
