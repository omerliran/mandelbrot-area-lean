module

public import MandelbrotArea.SurgeryShellCoverage
public import MandelbrotArea.PeerExtraction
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
# A strictly earlier center for every component of large normalized area
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Previous

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α : ℝ}

public theorem shape :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ H : ↑components,
      2*π ≤ jac H^2 * volume.real H.val →
      ∃ G : ↑components, period G < period H ∧
        dist (central G).val (central H).val * jac H < A := by
  obtain ⟨B,p,y⟩ := Punctures.Shape.area (by positivity : 0 < π/2)
  let A := max 1 (Punctures.Peers.buffer (8*B))
  refine ⟨A,le_max_left _ _,fun H h ↦ ?_⟩
  by_contra! k
  have j := jac_pos H
  have w : Schottky.clear (central H).val (A/jac H) (period H-1) := by
    intro z v i l e
    obtain ⟨G,rfl,q⟩ := LocalSize.hit e
    have b := Nat.le_of_dvd (Nat.succ_pos _) q
    have t := (lt_div_iff₀ j).mp (mem_ball.mp v)
    exact t.not_ge (k G (by omega))
  obtain ⟨r,f⟩ := Punctures.Peers.select H (A / jac H)
  obtain ⟨u,a⟩ := f _ p w ((le_max_right _ _).trans (div_mul_cancel₀ _ j.ne').ge)
  linarith only [h,(abs_lt.mp (y u a)).2]

public theorem old :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c n H}, c ∉ attracting → Cluster.Nearest c n H →
      10^22 ≤ times n H → ∃ G : ↑components, period G < period H ∧
        dist (central G).val (central H).val * jac H < A := by
  obtain ⟨A,p,v⟩ := shape
  exact ⟨A,p,fun {_ _ _} s h k ↦ v _ (Companion.elongated s h k)⟩

public theorem alternative :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℂ, c ∉ attracting → ∀ H : ↑components,
      (∃ G : ↑components, period G < period H ∧
        dist (central G).val (central H).val * jac H < A) ∨
      ∃ G : ↑components, dist (central H).val (central G).val * jac H ≤ 4 ∧
        dist c (central G).val + 1/(32768*jac H) ≤ dist c (central H).val ∧
        period G ≤ 8*10^20*period H := by
  obtain ⟨A,p,e⟩ := shape
  exact ⟨A,p,fun c s H ↦ (le_or_gt (2*π) (jac H^2 * volume.real H.val)).imp
    (e H) (Companion.move s H)⟩

end Previous

end
end MandelbrotArea.Periods.Surgery
