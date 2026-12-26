module

public import MandelbrotArea.LowCollarLift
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
# Propagation of a strip translation from one fiber
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {K U V : Set ℂ} {i j : Idx} {x y z : ℂ}
  {f g : ℂ → ℂ} {r h t p q ε δ : ℝ}

/-- For a physical periodic strip, one agreement between two lifted
points determines the increment throughout. -/
public theorem Layout.extend_period (S : Layout Idx) (i : Idx)
    (a : 0 < h) (b : 0 < p) (r : AnalyticOnNhd ℂ g (band h))
    (m : MapsTo g (band h) (band 1))
    (c : ∀ z ∈ band h, S.strip i (g (z+p)) = S.strip i (g z))
    (u : x ∈ band h) {n : ℤ} (v : g (x+p) = g x + (n:ℂ)*(S.width i:ℂ)) :
    StripShift g h p (n*S.width i) := by
  let P : ℂ → ℂ := fun z => z + p
  have q : MapsTo P (band h) (band h) := fun z y => (band_shift z p h).mpr y
  have e : AnalyticOnNhd ℂ P (band h) := fun _ _ => analyticAt_id.add analyticAt_const
  have k := S.strip_unique i (band_open h) (band_connected a).isPreconnected
    (r.comp e q) (m.comp q)
    (g := fun z => g z + (n:ℂ)*(S.width i:ℂ))
    (fun z y => (r _ y).add analyticAt_const)
    (fun z y => band_translate (m y) n _)
    (fun z y => (c _ y).trans ((S.turn i).project_int S.cover (m y) n).symm)
    u v
  exact ⟨b,r,fun z y => by
    rw [Complex.ofReal_mul,Complex.ofReal_intCast]
    exact k y⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
