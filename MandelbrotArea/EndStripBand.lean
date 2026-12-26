module

public import MandelbrotArea.EndStripBasic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Geometry of the unrolled collar
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {ε : ℝ} {x z : ℂ}

public theorem band_open (ε : ℝ) : IsOpen (band ε) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

public theorem band_convex (ε : ℝ) : Convex ℝ (band ε) :=
  (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt ε)

public theorem band_connected (a : 0 < ε) : IsConnected (band ε) :=
  (band_convex ε).isConnected ⟨⟨0, ε/2⟩, half_pos a, half_lt_self a⟩

public theorem band_simple (a : 0 < ε) : IsSimplyConnected (band ε) := by
  let _ := (band_convex ε).contractibleSpace (band_connected a).nonempty
  exact SimplyConnectedSpace.ofContractible _

public theorem band_add (i : z ∈ band ε) (n : ℤ) : z + (n:ℂ) ∈ band ε := by
  simpa [band] using i

public theorem band_near (a : 0 < ε) (e : x.im = 0) : x ∈ closure (band ε) := by
  have h : IsOpen {z : ℂ | z.im < ε} := isOpen_lt Complex.continuous_im continuous_const
  exact h.closure_inter (s := {z : ℂ | 0 < z.im})
    ⟨by simp [e], e.trans_lt a⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
