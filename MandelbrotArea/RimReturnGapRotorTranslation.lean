module

public import MandelbrotArea.RimReturnGapRotorPassage
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform multiplier control from the marked orbit
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Rotor
variable {θ ν μ : ℝ}

public theorem flat (A B K : ℝ) (p : 0 < α) (r : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ ε ∧
      ∀ {f : ℂ → ℂ} {z a : ℂ}, Motion f z a A B K α θ → dist a 1 < ε ∧ 1 ≤ 2*B*‖f 0‖ := by
  by_contra! v
  let E : ℕ → ℝ := fun n ↦ min ε (1/((n:ℝ)+1))
  have M (n : ℕ) : 0 < E n ∧ E n ≤ 1 ∧ E n ≤ ε := by
    refine ⟨lt_min r (by positivity),(min_le_right _ _).trans ?_,min_le_left _ _⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have q : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n ↦ (M n).1.le)) _
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact Eventually.of_forall fun n ↦ min_le_right _ _
  choose U Z P H J using fun n ↦ v _ (M n).1 (M n).2.1 (M n).2.2
  let X : ℕ → ℂ × ℂ × ℂ := fun n ↦ (P n,U n 0,Z n)
  have R (n : ℕ) : X n ∈ closedBall 0 2 ×ˢ closedBall 0 A ×ˢ closedBall 0 K := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,mem_closedBall_zero_iff.mpr (H n).shift,
      mem_closedBall_zero_iff.mpr (H n).initial⟩
    exact (H n).upper.trans (by linarith only [(M n).2.1])
  obtain ⟨⟨a,x,z⟩,_,φ,W,G⟩ := ((isCompact_closedBall 0 2).prod
    ((isCompact_closedBall 0 A).prod (isCompact_closedBall 0 K))).tendsto_subseq R
  obtain ⟨D,R⟩ := motion_limit (x:=x) (z:=z) (a:=a) (U:=U ∘ φ) (Z:=Z ∘ φ) (P:=P ∘ φ)
    p (fun n ↦ H _) (q.comp W.tendsto_atTop) G.fst_nhds G.snd_nhds.fst_nhds G.snd_nhds.snd_nhds
  have T : ∀ᶠ n in atTop, dist (P (φ n)) 1 < ε := by
    have Q : Tendsto (P ∘ φ) atTop (𝓝 a) := G.fst_nhds
    rw [D] at Q
    exact Metric.tendsto_nhds.mp Q ε r
  have S : Tendsto (fun n ↦ U (φ n) 0) atTop (𝓝 x) := G.snd_nhds.fst_nhds
  have Y : 2*B*‖x‖ ≤ 1 := by
    apply le_of_tendsto (S.norm.const_mul (2*B))
    filter_upwards [T] with n t
    exact (J (φ n) t).le
  linarith only [R,Y]

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
