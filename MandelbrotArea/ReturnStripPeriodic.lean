module

public import MandelbrotArea.ReturnStripBasic

/-!
# Periodicity of the quadratic image of the chosen return lift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x : ℂ} {h : ℝ} {S : Layout (Fin (m+1))}
  {K : Set ℂ} {H g : ℂ → ℂ}

public theorem ReturnStrip.periodic (d : ReturnStrip S x K h H g) :
    ∀ z ∈ band 1, quad x (g (z+S.width 0)) = quad x (g z) := by
  let f := quad x ∘ g
  have c : ContinuousOn f (band 1) :=
    (show Continuous (quad x) from raw_cont x 1).comp_continuousOn d.over.map.reg.continuousOn
  have shift : MapsTo (fun z : ℂ => z + S.width 0) (band 1) (band 1) :=
    fun _ hz => (band_shift _ _ _).mpr hz
  have over (z : ℂ) (hz : z ∈ band 1) : (quad x)^[m] (f z) = S.strip 0 z :=
    d.over.over z hz
  obtain ⟨a, ha⟩ := (band_connected d.pos).nonempty
  have full := band_thin (d.small.trans (half_lt_self one_pos)).le ha
  have eq : f (a + S.width 0) = f a := by
    unfold f
    rw [comp_apply, comp_apply, d.agree _ ((band_shift _ _ _).mpr ha), d.agree a ha,
      (S.stripEnd 0).step a full]
  have same := raw_unique (x := x) m (band_convex 1).isPreconnected
    (c.comp (continuous_id.add continuous_const).continuousOn shift) c
    (fun z hz => (over _ (shift hz)).trans (((S.stripEnd 0).step z hz).trans (over z hz).symm))
    (fun z hz => by
      rw [rawBad, mem_preimage, over z hz]
      exact disjoint_left.mp (d.pair.clear.mono_right (rawPost_mono x (Nat.le_succ m)))
        (S.strip_in 0 hz)) full eq
  exact fun _ hz => same hz

end MandelbrotArea.Periods.Renorm.Coverage.Surface
