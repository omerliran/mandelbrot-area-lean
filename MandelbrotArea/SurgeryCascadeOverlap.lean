module

public import MandelbrotArea.SurgeryYoungerContact
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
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
# The two equal-radius inverse disks agree on their overlap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


public lemma overlap (G : Pullback c y n R g) (F : Pullback c z n R f)
    (l : v ∈ disk) (h : g v = f 0) :
    ∀ {w}, w ∈ disk → w-v ∈ disk → g w = f (w-v) := by
  let U := ball (0:ℂ) 1 ∩ ball v 1
  have a : AnalyticOnNhd ℂ g U := fun _ m ↦ G.ana _ m.1
  have b (w) (m : w ∈ U) : w-v ∈ disk := by
    rw [Renorm.disk,mem_ball_zero_iff,← dist_eq_norm]
    exact mem_ball.mp m.2
  let k := fun w ↦ f (w-v)
  have d : AnalyticOnNhd ℂ k U :=
    fun w m ↦ (F.ana _ (b w m)).comp (f:=fun x ↦ x-v)
      (analyticAt_id.sub analyticAt_const)
  have u : v ∈ U := ⟨l,mem_ball_self one_pos⟩
  have e : k v = f 0 := by rw [show k v = f (v-v) from rfl,sub_self]
  have t : deriv ((quad c)^[n]) (f 0) ≠ 0 := by
    have m := F.slope Charts.center_mem
    rw [(state _ _ _).2.deriv]
    exact norm_pos_iff.mp (pos_of_mul_pos_left (F.pos.trans_eq m.symm) (norm_nonneg _))
  have j := (iterate_entire c n (f 0) (mem_univ _)).hasStrictDerivAt.eventually_left_inverse t
  have p := (a _ u).continuousAt
  have q := (d _ u).continuousAt
  rw [ContinuousAt,h] at p
  rw [ContinuousAt,e] at q
  have r : y + (R:ℂ)*v = z := by
    rw [← G.solves _ l,h,F.solves _ Charts.center_mem,mul_zero,add_zero]
  have m : EqOn g k U := by
    apply a.eqOn_of_preconnected_of_eventuallyEq d
      ((convex_ball (0:ℂ) 1).inter (convex_ball v 1)).isPreconnected u
    filter_upwards [p.eventually j,q.eventually j,(isOpen_ball.inter isOpen_ball).mem_nhds u]
      with w x y h₀
    have L : (quad c)^[n] (g w) = (quad c)^[n] (k w) := by
      unfold k
      rw [G.solves _ h₀.1,F.solves _ (b _ h₀),← r]
      ring
    rw [L] at x
    exact x.symm.trans y
  intro w r l
  exact m ⟨r,by rwa [Renorm.disk,mem_ball_zero_iff,← dist_eq_norm,← mem_ball] at l⟩

end Cascade

end
end MandelbrotArea.Periods.Surgery
