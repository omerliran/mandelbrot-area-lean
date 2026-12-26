module

public import MandelbrotArea.AnnulusTurnSquare
public import MandelbrotArea.AnnulusTurnUnique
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
# Transporting the strip translation around a moving loop
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U K : Set ℂ}
  {f g F P C : ℂ → ℂ} {h s t p r : ℝ} {x y z : ℂ}
  {γ β : I → ℂ} {H : I × I → ℂ}

/-- Free motion of a closed loop in the exterior preserves its
one-turn property, even when the basepoint moves. -/
public theorem Layout.OneTurn.transport (a : S.OneTurn i γ)
    (c : Continuous H) (m : ∀ b, H b ∈ S.region)
    (p : ∀ u, H (0,u) = γ u) (q : ∀ u, H (1,u) = β u)
    (e : ∀ t, H (t,1) = H (t,0)) : S.OneTurn i β := by
  obtain ⟨l,r,k,v,h⟩ := a
  obtain ⟨Q,b,w,o,d⟩ := S.square i c m (k 0) ((v 0).trans (p 0).symm)
  have left (t : I) : Continuous (fun u : I => Q (t,u)) :=
    b.comp (continuous_const.prodMk continuous_id')
  have right (u : I) : Continuous (fun t : I => Q (t,u)) :=
    b.comp (continuous_id'.prodMk continuous_const)
  have z := S.path_unique i (left 0) r (fun u => w (0,u)) k
    (fun u => (o _).trans ((p u).trans (v u).symm)) d
  have ed := S.path_unique i (right 1)
    ((right 0).add (continuous_const (y := (S.width i:ℂ))))
    (fun t => w (t,1)) (fun t => (band_shift _ _ _).mpr (w (t,0)))
    (fun t => (o _).trans ((e t).trans ((o (t,0)).symm.trans
      ((S.turn i).project_step S.cover (w (t,0))).symm)))
    (show Q (0,1) = Q (0,0) + S.width i by rw [z 1,z 0,h])
  exact ⟨_,left 1,fun u => w (1,u),fun u => (o _).trans (q u),ed 1⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
