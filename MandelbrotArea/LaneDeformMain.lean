module

public import MandelbrotArea.LaneDeformLift
public import MandelbrotArea.LaneDeformAcross
public import MandelbrotArea.LaneDeformConnect
public import MandelbrotArea.LaneDeformImage
public import MandelbrotArea.LaneDeformOff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Simultaneous continuous lift on retained verticals and the whole bottom
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a x y z w : ℂ} {K U V Z T : Set ℂ} {P Q F G g : ℂ → ℂ}
  {R r s u : ℝ} {J : Set ℝ} {t : I}

/-- Lift first along the floor, then in the direction of each retained
vertical. Homotopy lifting does not require an open set of parameters. -/
public theorem Passage.lift_retained (h : s ∈ E.baseInterval)
    (q : Projection U P) (o : IsOpen U)
    (c : ContinuousOn F (E.retained J)) (n : MapsTo F (E.retained J) U) :
    ∃ G, LiftsOn P (E.retained J) F G := by
  have i := n (retained_floor h J)
  rw [← q.onto] at i
  obtain ⟨y,m,e⟩ := i
  have a := acrossFloor_maps h J
  have b := riseFromFloor_maps E J
  have start : LiftsOn P (E.retained J) (fun z => F (acrossFloor s (0,z))) (fun _ => y) := by
    refine ⟨continuousOn_const,fun _ _ => m,fun _ _ => ?_⟩
    simpa [acrossFloor] using e
  obtain ⟨G,l⟩ := q.deform o (c.comp (acrossFloor_cont s).continuousOn a) (n.comp a) start
  have j : LiftsOn P (E.retained J) (fun z => F (riseFromFloor (0,z))) G :=
    l.congr (by intro z _; simp [acrossFloor,riseFromFloor])
  obtain ⟨H,d⟩ := q.deform o (c.comp riseFromFloor_cont.continuousOn b) (n.comp b) j
  refine ⟨H,d.congr ?_⟩
  intro z _
  have k : riseFromFloor (1,z) = z := by
    apply Complex.ext <;> simp [riseFromFloor,xy_re,xy_im]
  exact congrArg F k

/-- A single continuous lift on the physical points of the lane,
including the entire uncut bottom. -/
public theorem Lane.physical_lift (l : Lane S) (q : Projection U P) (o : IsOpen U)
    (c : Continuous g) (n : MapsTo g (l.rep.physical J) U) :
    ∃ G, LiftsOn P (l.rep.physical J) g G := by
  have i := l.rep.retained_sub J
  have a := l.rep.box_cont.mono i
  have m : MapsTo (g ∘ l.rep.start.chart) (l.rep.retained J) U :=
    fun _ h => n (mem_image_of_mem _ h)
  obtain ⟨F,b⟩ := Passage.lift_retained (l.along_mem 0) q o (c.comp_continuousOn a) m
  exact b.descend l.rep.box_cont l.rep.box_inj l.rep.box_compact i
/-- Only a bound on the projected compact box and an unpunctured
bottom are needed. No choice of slits enters the lift. -/
public theorem Lane.lift_trimmed (l : Lane S) (q : Projection (punctured V R) P)
    (p : 0 < R) (k : V.Finite) (c : Continuous g)
    (i : MapsTo g (l.rep.start.chart '' l.rep.box) (closedBall 0 R))
    (n : Disjoint l.rep.floorSet (g ⁻¹' V)) (b : g ⁻¹' V ⊆ T) :
    ∃ G, LiftsOn P (l.rep.physical (l.rep.trimmed T)) g G := by
  apply l.physical_lift q (punctured_open _ _ k) c
  intro z h
  exact ⟨closedBall_subset_ball (by linarith : R < 2*R) (i (l.rep.physical_sub _ h)),
    disjoint_left.mp (l.rep.physical_clear n b) h⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
