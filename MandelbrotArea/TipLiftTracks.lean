module

public import MandelbrotArea.TipLiftBasic

/-!
# Matching both lifted ends along the tracks of the tips
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i j : Idx}
  {X Y X' Y' : Side S} {r s : ℝ} {g : ℂ → ℂ}
  {v w η ξ : C(I,ℂ)} {F Q : I × I → ℂ}

public theorem TipLift.track (k : TipLift S F v Q) {t : I}
    (p : r ≤ 1/2) (a : v t ∈ X.lowBand r) (b : ∀ u, F (u,t) ∈ S.pool i r) :
    Q (1,t) ∈ X.lowBand r := by
  have c : Continuous (fun u : I => Q (u,t)) :=
    k.cont.comp (continuous_id.prodMk continuous_const)
  have over (u : I) : S.proj (Q (u,t)) ∈ S.pool i r := by
    rw [k.over]
    exact b u
  have start : Q (0,t) ∈ X.lowBand r := by rwa [k.start]
  exact X.stays (γ := fun u : I => Q (u,t)) (i := i) p isPreconnected_univ
    c.continuousOn (fun u _ => k.inside (u,t)) (fun u _ => over u)
    (mem_univ 0) start (mem_univ 1)

public theorem TipLift.ends (k : TipLift S F v Q)
    (h : TipSquare S.region (S.pool i r) (S.pool j r) η ξ F)
    (d : ClosedDeck S.proj g) (e : ∀ t, Q (1,t) = g (w t))
    (a : LowTips X Y s v) (b : LowTips X' Y' s w) (p : s ≤ r) (q : r ≤ 1/2) :
    X'.move d = X ∧ Y'.move d = Y := by
  have moved {Z : Side S} {t : I} (m : w t ∈ Z.lowBand s) :
      Q (1,t) ∈ (Z.move d).lowBand r := by
    rw [e]
    exact ⟨d.map.bij.mapsTo m.1,(Z.move_height d m.1).trans_lt (m.2.trans_le p)⟩
  exact ⟨Side.low_unique q (moved b.left) (k.track q (a.mono p).left h.first),
    Side.low_unique q (moved b.right) (k.track q (a.mono p).right h.last)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
