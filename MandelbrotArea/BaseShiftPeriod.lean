module

public import MandelbrotArea.BaseShiftBasic

/-!
# Exact horizontal translations of a canonical end
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {i : Idx} {g : ℂ → ℂ}

public theorem Layout.translation (S : Layout Idx) (i : Idx) (n : ℤ) :
    ∃ g : ℂ → ℂ, ClosedDeck S.proj g ∧ g '' (S.side i).arc = (S.side i).arc ∧
      ∀ z ∈ disk, (S.side i).place (g z) = (S.side i).place z + (n:ℂ)*(S.width i:ℂ) := by
  obtain ⟨g,d,e,r,-⟩ := (S.endLift i).period (S.collars.port i) S.cover S.domain n
  obtain ⟨t,f⟩ := d.horiz (S.endLift i).toBank (S.turn i).ordered e
  obtain ⟨x,j⟩ := (band_connected (S.collars.port i).thick).nonempty
  have a := f _ ((S.endLift i).inside j)
  rw [r x j] at a
  have b : (t:ℂ) = (n:ℂ)*(S.width i:ℂ) :=
    add_left_cancel (a.symm.trans ((S.turn i).int_upper (S.endLift i).toBank j n))
  refine ⟨g,d,e,fun z m => ?_⟩
  rw [← b]
  exact f z m

public theorem Layout.quantized (d : ClosedDeck S.proj g) (e : g '' (S.side i).arc = (S.side i).arc) :
    ∃ n : ℤ, ∀ z ∈ disk, (S.side i).place (g z) = (S.side i).place z + (n:ℂ)*(S.width i:ℂ) :=
  (S.turn i).action_int S.cover (S.endLift i) (S.collars.port i) d e

end MandelbrotArea.Periods.Renorm.Coverage.Surface
