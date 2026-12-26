module

public import MandelbrotArea.RawSheetMain
public import MandelbrotArea.RawSheetRegular
public import MandelbrotArea.RawSheetMove
public import MandelbrotArea.RawSheetLift
public import MandelbrotArea.HalfCylinderCollision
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
# One inverse iterate on the auxiliary disk recovers the whole physical lane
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
  {j n k : ℕ} {H : ℂ → ℂ} {X : Type} [TopologicalSpace X]
  {A : Set X} {f h : X → ℂ} {v : X}

/-- A chart on an arbitrary physical subset of the plane and a common
inverse defined on the entire covering disk. -/
public structure Recovered (x : ℂ) (n : ℕ) (P : ℂ → ℂ) (K : Set ℂ)
    (G F : ℂ → ℂ) : Prop where
  lift : LiftsOn P K (quad x)^[n] G
  sheet : RawSheet x n P F
  left : LeftInvOn F G K

public theorem Recovered.inj (d : Recovered x n P K G F) : InjOn G K := d.left.injOn

public theorem Recovered.move (d : Recovered x n P K G F) (b : Deck P Q) :
    Recovered x n P K (Q ∘ G) (F ∘ invFunOn Q disk) :=
  ⟨d.lift.move b,d.sheet.move b,fun _ h => (d.lift.undo b F h).trans (d.left h)⟩

public theorem Recovered.align (d : Recovered x n P K G F) (q : Projection U P)
    (o : IsOpen U) (i : z ∈ K) (t : w ∈ disk) (e : P w = (quad x)^[n] z) :
    ∃ Q, ClosedDeck P Q ∧ (Q ∘ G) z = w ∧
      Recovered x n P K (Q ∘ G) (F ∘ invFunOn Q disk) := by
  obtain ⟨Q,b,h⟩ := q.closed_transitive o (d.lift.into i) t (e.trans (d.lift.proj _ i).symm)
  exact ⟨Q,b,h,d.move b.toDeck⟩

/-- Every point of a retained lane is recovered by the same analytic
choice of the inverse iterate on the auxiliary disk. -/
public theorem Lane.recover_trimmed (l : Lane S)
    (q : Projection (punctured (rawPost x n) R) P) (p : 0 < R)
    (i : MapsTo (quad x)^[n] (l.rep.start.chart '' l.rep.box) (closedBall 0 R))
    (b : Disjoint l.rep.floorSet (rawBad x n)) (t : rawBad x n ⊆ T) :
    ∃ G F, Recovered x n P (l.rep.physical (l.rep.trimmed T)) G F := by
  obtain ⟨G,c⟩ := l.lift_trimmed q p (rawPost_finite _ _) (raw_cont x n) i b t
  have k : IsConnected (l.rep.physical (l.rep.trimmed T)) :=
    ⟨⟨_,l.rep.floor_physical _ ⟨_,l.along_mem 0,rfl⟩⟩,l.rep.physical_connected _⟩
  obtain ⟨F,d,j⟩ := c.recover q (disjoint_left.mpr fun _ h => h.2) k
  exact ⟨G,F,c,d,j⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
