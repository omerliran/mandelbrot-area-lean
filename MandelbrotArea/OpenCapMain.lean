module

public import MandelbrotArea.OpenCapOrigin
public import MandelbrotArea.OpenCapUnit
public import MandelbrotArea.OpenCapRay
public import MandelbrotArea.OpenCapReverse
public import MandelbrotArea.OpenCapTravel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Straightening a cap with unrestricted winding at its marked end
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y z : ℂ} {f g : ℂ → ℂ}
  {γ η ρ τ : C(I,ℂ)} {s t : I}

/-- A cap can wind infinitely often about its initial mark. Its class
still depends only on the tip inside a single marked disk. -/
public theorem OpenCap.straighten (h : OpenCap M U x γ) (d : CapChart M U x g) :
    Same M γ (d.ray (h.inside 1)) := by
  let a : C(I,ℂ) := ⟨invFunOn g disk ∘ γ,
    d.diskMap.inverse.continuousOn.comp_continuous γ.continuous h.inside⟩
  have m (t : I) : a t ∈ disk := (invFunOn_pos (d.diskMap.bij.surjOn (h.inside t))).1
  have b (t : I) : g (a t) = γ t := d.diskMap.bij.invOn_invFunOn.2 (h.inside t)
  have z0 : (0:ℂ) ∈ disk := mem_ball_self one_pos
  have az : a 0 = 0 := d.diskMap.bij.injOn (m 0) z0
    ((b 0).trans (h.start.trans d.center.symm))
  have k (t : I) (e : t ≠ 0) : a t ≠ 0 := by
    intro r
    exact h.miss t e ((d.unique _ (h.inside t)).mpr
      ((b t).symm.trans ((congrArg g r).trans d.center)))
  obtain ⟨w,s0,s1,i,j,u⟩ := cap_deform az m k
  refine same_square (g ∘ capDeform a)
    (d.diskMap.analytic.continuousOn.comp_continuous (cap_deform_cont az) w)
    (fun t => (congrArg g (s0 t)).trans (b t)) (fun t => congrArg g (s1 t))
    (fun v => (congrArg g (i v)).trans (d.center.trans h.start.symm))
    (fun v => (congrArg g (j v)).trans (b 1)) ?_
  intro v e _ hM
  exact u v e (d.diskMap.bij.injOn (w v) z0
    (((d.unique _ (d.diskMap.bij.mapsTo (w v))).mp hM).trans d.center.symm))

public theorem OpenCap.same (a : OpenCap M U x γ) (b : OpenCap M U x η)
    (d : CapChart M U x g) (q : γ 1 = η 1) : Same M γ η := by
  have e : d.ray (a.inside 1) = d.ray (b.inside 1) := by
    apply ContinuousMap.ext
    intro t
    change capRay g (γ 1) t = capRay g (η 1) t
    rw [q]
  have p := a.straighten d
  rw [e] at p
  exact p.trans (b.straighten d).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
