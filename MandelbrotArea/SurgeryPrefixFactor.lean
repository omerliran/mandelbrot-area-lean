module

public import MandelbrotArea.SurgeryStripCoverage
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
# The last complete-cycle prefix on the same local support
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Prefix

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

@[expose] public def complete (n : ℕ) (H : ↑components) :=
  n / period H * period H

public lemma complete_le (n : ℕ) (H : ↑components) : complete n H ≤ n :=
  Nat.div_mul_le_self _ _

public lemma factor (s : c ∉ attracting) (h : H ∈ Circuit.near c n R) :
    (dist c (central H).val * jac H)^(n/period H) =
      ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) (central H).val‖ *
        ‖Crowd.outside c n (complete n H) R (central H).val‖ := by
  let m := complete n H
  let I := Circuit.near c n R
  let F := fun z ↦ Cluster.block c m (I.erase H) z * Crowd.outside c n m R z
  have a : ∀ z, AnalyticAt ℂ F z := fun z ↦
    (Cluster.block_analytic _ _ _ _).mul (outside_analytic _ _ _ _ _)
  obtain ⟨g,b,e,k⟩ := Cluster.one_factor s H m
  have w : g =ᶠ[𝓝[≠] (central H).val] F := by
    filter_upwards [self_mem_nhdsWithin] with z y
    change z ≠ (central H).val at y
    apply mul_left_cancel₀ (Cluster.piece_ne s y m)
    rw [← e,Crowd.split s (complete_le n H) R,Cluster.block,← Finset.mul_prod_erase _ _ h,
      mul_assoc]
    rfl
  have q : Tendsto g (𝓝[≠] (central H).val) (𝓝 (g (central H).val)) :=
    (b _).continuousAt.continuousWithinAt
  have p : Tendsto F (𝓝[≠] (central H).val) (𝓝 (F (central H).val)) :=
    (a _).continuousAt.continuousWithinAt
  have y := tendsto_nhds_unique (q.congr' w) p
  rw [y] at k
  unfold F m complete at k
  rw [Nat.mul_div_cancel _ (period_pos H),Nat.mul_mod_left,
    show dyn (central H).val 0 = 1 by rfl,norm_one,mul_one,norm_mul] at k
  exact k.symm

public lemma complete_weight (n : ℕ) (H G : ↑components) :
    complete n H / period G ≤ Cluster.weight n H G := by
  have e : complete n H + n%period H = n :=
    by rw [complete,mul_comm,add_comm,Nat.mod_add_div]
  have q : complete n H / period G + n%period H/period G ≤ n/period G := by
    rw [Nat.le_div_iff_mul_le (period_pos G),add_mul]
    exact le_trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)) e.le
  unfold Cluster.weight
  omega

end Prefix

end
end MandelbrotArea.Periods.Surgery
