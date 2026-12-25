module

public import MandelbrotArea.MovingGermTriple
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Joint continuity of the vertical derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace OrbitPatch
open Renorm Renorm.Recurrence Extremal Motion
open Renorm.Visits.Punctures
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {F G : ℂ → ℂ → ℂ} {Y : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

/-- Joint continuity and vertical analyticity give joint continuity of
the vertical derivative. No analyticity in the parameter is needed. -/
public theorem vertical
    (d : ∀ᶠ p : ℂ × ℂ in 𝓝 (a,x), ContinuousAt (uncurry F) p ∧
      AnalyticAt ℂ (F p.1) p.2) :
    ContinuousAt (fun p : ℂ × ℂ ↦ deriv (F p.1) p.2) (a,x) := by
  obtain ⟨A,i,V,j,r⟩ := mem_nhds_prod_iff.mp d
  have k : x ∈ interior V := mem_interior_iff_mem_nhds.mpr j
  have s (b) (l : b ∈ A) (z) (u : z ∈ interior V) :
      ContinuousAt (uncurry F) (b,z) ∧ AnalyticAt ℂ (F b) z :=
    r (show (b,z) ∈ A ×ˢ V from ⟨l,interior_subset u⟩)
  have a₀ := mem_of_mem_nhds i
  have y : TendstoLocallyUniformlyOn F (F a) (𝓝 a) (interior V) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε q z m
    have v : ContinuousAt (fun p : ℂ × ℂ ↦ dist (F a p.2) (F p.1 p.2)) (a,z) :=
      ((s a a₀ _ m).2.continuousAt.comp_of_eq continuousAt_snd rfl).dist (s a a₀ _ m).1
    obtain ⟨B,b,T,t,u⟩ := mem_nhds_prod_iff.mp (v.eventually
      (gt_mem_nhds (show dist (F a z) (F a z) < ε by rwa [dist_self])))
    exact ⟨T,mem_nhdsWithin_of_mem_nhds t,mem_of_superset b fun _ h w l ↦
      u (show (_,w) ∈ B ×ˢ T from ⟨h,l⟩)⟩
  have e : AnalyticOnNhd ℂ (F a) (interior V) := fun z h ↦ (s _ a₀ z h).2
  have w := y.deriv (mem_of_superset i fun t h ↦
    (show AnalyticOnNhd ℂ (F t) (interior V) from fun z m ↦ (s _ h z m).2).differentiableOn)
    isOpen_interior
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨T,t,b⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp w _ (half_pos p) x k
  rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds k)] at t
  have q := (e x k).deriv.continuousAt
  filter_upwards [continuousAt_fst.eventually b,continuousAt_snd.preimage_mem_nhds t,
    (q.comp_of_eq continuousAt_snd rfl).eventually (ball_mem_nhds _ (half_pos p))] with l u m z
  have h : dist (deriv (F a) l.2) (deriv (F l.1) l.2) < ε/2 := u _ m
  have g : dist (deriv (F a) l.2) (deriv (F a) x) < ε/2 := mem_ball.mp z
  exact lt_of_le_of_lt (dist_triangle _ (deriv (F a) l.2) _) (by
    rw [dist_comm _ (deriv (F a) l.2)]; exact add_halves ε ▸ add_lt_add h g)

end OrbitPatch
end
end MandelbrotArea.Periods.Parapuzzle
