module

public import MandelbrotArea.ChosenReturnBasic

/-!
# Identifying the regular inverse on the central return disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {S : Layout (Fin (m+1))} {x : ℂ} {K : Set ℂ} {h : ℝ} {H : ℂ → ℂ}

public theorem ReturnPair.identify (p : ReturnPair S x K h)
    (d : ReturnInverse x m (S.pool 0 h) H) :
    ∀ z ∈ K, H ((quad x)^[m+1] z) = quad x z := by
  have into : MapsTo (quad x)^[m+1] K (S.pool 0 h) := by
    intro z hz
    apply S.island_pool 0 h
    rw [← p.image]
    exact mem_image_of_mem _ hz
  have c : Continuous (quad x) := (continuous_id.pow 2).add continuous_const
  have e : EqOn (H ∘ (quad x)^[m+1]) (quad x) K := by
    refine raw_unique (x := x) m p.conn
      (d.reg.continuousOn.comp (c.iterate _).continuousOn into) c.continuousOn ?_ ?_ p.zero ?_
    · intro z hz
      rw [comp_apply, d.over _ (into hz), iterate_succ_apply]
    · intro z hz
      rw [rawBad, mem_preimage, ← iterate_succ_apply]
      exact disjoint_left.mp p.avoid (into hz)
    · rw [comp_apply, d.center]
      simp [quad]
  exact fun _ hz => e hz

end MandelbrotArea.Periods.Renorm.Coverage.Surface
