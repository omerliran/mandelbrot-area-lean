module

public import MandelbrotArea.DiskCoverInf
public import MandelbrotArea.DiskCoverLimit
public import MandelbrotArea.DiskCoverMax

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

/-!
# Compactness without any bound on the number of sheets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

/-- Compactness of the section property, without a common bound on
the number of sheets or any a priori lower derivative estimate. -/
public theorem Trial.limit (c : ∀ i, Trial U (F i))
    (t : TendstoLocallyUniformlyOn F P (L : Filter ι) disk)
    (a : AnalyticOnNhd ℂ P disk) : Trial U P := by
  have f : P 0 = 0 := tendsto_nhds_unique (t.tendsto_at center_disk)
    (tendsto_const_nhds.congr fun i => (c i).fix.symm)
  have b := into_of_limit_disk open_disk (convex_ball (0:ℂ) 1).isPreconnected
    (Eventually.of_forall fun i => (c i).into) t a center_disk (f.symm ▸ center_disk)
  refine ⟨a,b,f,?_⟩
  intro V o s j x p y
  obtain ⟨H,k⟩ := branch_limit c t o s j p y
  obtain ⟨h,u,l,_⟩ := normal_disk L o (F := H) (k.mono fun i e => ⟨e.1.analytic,e.1.into⟩)
  have e : h (P x) = x := tendsto_nhds_unique
    (eval_disk l o y (u _ y) (t.tendsto_at p))
    (tendsto_const_nhds.congr' (k.mono fun _ d => d.2.symm))
  have m := into_of_limit_disk o s.isPathConnected.isConnected.isPreconnected
    (k.mono fun _ z => z.1.into) l u y (e.symm ▸ p)
  refine ⟨h,⟨u,m,?_⟩,e⟩
  intro z hz
  exact tendsto_nhds_unique (eval_disk t open_disk (m hz) (a _ (m hz)) (l.tendsto_at hz))
    (tendsto_const_nhds.congr' (k.mono fun _ q => (q.1.right z hz).symm))

/-- Minimize the derivative norm at the origin. -/
public theorem minimum (s : U ⊆ disk) :
    ∃ P, Trial U P ∧ ∀ ⦃Q⦄, Trial U Q → ‖deriv P 0‖ ≤ ‖deriv Q 0‖ := by
  obtain ⟨F,L,p,e⟩ := trial_sequence s
  obtain ⟨P,a,t,d⟩ := normal_disk L open_disk (F := F)
    (Eventually.of_forall fun i => ⟨(p i).analytic,(p i).into⟩)
  exact ⟨P,Trial.limit p t a,e (P := P) (d.tendsto_at center_disk)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
