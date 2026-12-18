module

public import MandelbrotArea.SurgeryLayerPacket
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
# Contact supplied by a single tight packet of arbitrary multiplicity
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


@[expose] public def remainder (c : ℂ) (C : ℝ) (n : ℕ) (R : ℝ) (H : ↑components)
    (J : Finset (↑components)) :=
  loss c C n R (dist c (central H).val) + total c n (dist c (central H).val) (disk c n R \ J)

public theorem Packet.contact (v : Packet c H (disk c n R) J M) (u : c ∉ attracting)
    (a : 1 ≤ C) (l : Low c C n) (t : period H ≤ n) (w : dist c (central H).val ≤ R)
    (m : 0 ≤ M) (b : remainder c C n R H J ≤ M * mass n J) :
    dist c (central H).val * jac H ≤ C * Real.exp M := by
  apply Layer.contact u a l t w
  unfold remainder at b
  linarith only [v.sum u t m,b]

public theorem Packet.chart (v : Packet c H (disk c n R) J M) (u : c ∉ attracting)
    (a : 1 ≤ C) (l : Low c C n) (t : period H ≤ n) (w : dist c (central H).val ≤ R)
    (m : 0 ≤ M) (b : remainder c C n R H J ≤ M * mass n J) :
    Distortion.Chart c H (1/(4*(C*Real.exp M))) (16*π) :=
  chart_at_center u (mul_pos (one_pos.trans_le a) (Real.exp_pos _)) (v.contact u a l t w m b)

public theorem failure (u : c ∉ attracting) (a : 1 ≤ C) (f : ¬Ample c) (m : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, Low c C n → ∀ H : ↑components, period H ≤ n →
      dist c (central H).val ≤ δ → ∀ R, dist c (central H).val ≤ R →
      ∀ J, Packet c H (disk c n R) J M →
        M * mass n J < remainder c C n R H J := by
  obtain ⟨δ,p,e⟩ := Terminal.cost_near f u (mul_pos (one_pos.trans_le a) (Real.exp_pos M))
  refine ⟨δ,p,fun n l H t h R w J v ↦ lt_of_not_ge fun b ↦ ?_⟩
  exact (e H (by rwa [mem_closedBall,dist_comm])).not_ge (v.contact u a l t w m b)

end Layer

end
end MandelbrotArea.Periods.Surgery
