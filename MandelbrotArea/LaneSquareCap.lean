module

public import MandelbrotArea.LaneSquareBasic

/-!
# Continuous outward caps along a gate of a lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {l : Lane S} {a : Bool}

public theorem Gate.input (p : Gate l a) (u t : I) :
    (t.val : ℂ) * p.dir u ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg t.property.1, p.unit u, mul_one]
  exact t.property.2

@[expose] public def Gate.cap (p : Gate l a) (u : I) : C(I,ℂ) :=
  ⟨fun t => S.chart p.label ((t.val : ℂ) * p.dir u),
    (S.closedChart p.label).reg.continuousOn.comp_continuous
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      (p.input u)⟩

public theorem Gate.cap_cont (p : Gate l a) :
    Continuous (fun q : I × I => p.cap q.1 q.2) :=
  (S.closedChart p.label).reg.continuousOn.comp_continuous
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (p.cont.comp continuous_fst)) (fun q => p.input q.1 q.2)

public theorem Gate.cap_ok (p : Gate l a) (u : I)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    OpenCap S.marks (S.island p.label) (S.chart p.label 0) (p.cap u) := by
  have inside (t : I) : p.cap u t ∈ S.island p.label :=
    (S.closedChart p.label).bij.mapsTo (p.input u t)
  refine ⟨?_,inside,?_⟩
  · simp [Gate.cap]
  intro t h m
  have e := (S.pool_mark d le_rfl (S.island_pool p.label (1/2) (inside t))).mp m
  have nz : p.dir u ≠ 0 := norm_ne_zero_iff.mp ((p.unit u).trans_ne one_ne_zero)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (unitInterval.coe_ne_zero.mpr h)) nz
    ((S.closedChart p.label).inj (p.input u t) (mem_closedBall_self zero_le_one) e)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
