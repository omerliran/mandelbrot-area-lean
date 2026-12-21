module

public import MandelbrotArea.RadialSumPackingContinuity
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# One choice of logarithm across all parameter values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

public lemma local_choice (s : IsOpen S)
    (a : ∀ᶠ n in atTop, ContinuousOn (Y n) S)
    (b : ∀ z ∈ S, Tendsto (fun i : ℕ × ℂ ↦ Complex.exp (Y i.1 i.2)) (atTop ×ˢ 𝓝 z) (𝓝 1))
    (u : x ∈ S) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun n ↦ Y n x-Y n y) atTop (𝓝 0) := by
  obtain ⟨p,l,q,d,t⟩ := eventually_prod_iff.mp
    ((b x u).eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
  obtain ⟨r,g,w⟩ := Metric.mem_nhds_iff.mp (inter_mem (s.mem_nhds u) d)
  have D : ball x r ⊆ S := w.trans inter_subset_left
  have v z (h : z ∈ S) :
      Tendsto (fun n ↦ Complex.log (Complex.exp (Y n z))) atTop (𝓝 0) := by
    have k : Tendsto (fun n : ℕ ↦ (n,z)) atTop (atTop ×ˢ 𝓝 z) :=
      tendsto_id.prodMk tendsto_const_nhds
    have m := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp ((b z h).comp k)
    rw [Complex.log_one] at m
    exact m
  filter_upwards [ball_mem_nhds _ g] with y h
  have m := (v x u).sub (v y (D h))
  rw [sub_zero] at m
  apply m.congr'
  filter_upwards [l,a] with n c e
  have o := e.mono D
  have f := o.cexp.clog (fun _ j ↦ t c (w j).2)
  have k := log_unique (convex_ball _ _).isPreconnected o f (fun _ _ ↦
    (Complex.exp_log (Complex.exp_ne_zero _)).symm) (mem_ball_self g) h
  linear_combination -k

/-- Local uniform convergence of exponentials to one determines
the differences of the logarithms on the whole connected set. -/
public lemma log_differences (s : IsOpen S) (v : IsPreconnected S)
    (a : ∀ᶠ n in atTop, ContinuousOn (Y n) S)
    (b : ∀ z ∈ S, Tendsto (fun i : ℕ × ℂ ↦ Complex.exp (Y i.1 i.2)) (atTop ×ˢ 𝓝 z) (𝓝 1))
    (u : x ∈ S) (d : y ∈ S) : Tendsto (fun n ↦ Y n x-Y n y) atTop (𝓝 0) := by
  apply v.induction₂ (fun x y ↦ Tendsto (fun n ↦ Y n x-Y n y) atTop (𝓝 0))
    (fun _ h ↦ (local_choice s a b h).filter_mono nhdsWithin_le_nhds) _ _ u d
  · intro x y z _ _ _ h k
    simpa only [sub_add_sub_cancel,add_zero] using h.add k
  intro x y _ _ h
  simpa only [neg_sub,neg_zero] using h.neg

end Packing

end
end MandelbrotArea.Periods.Renorm
