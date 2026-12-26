module

public import MandelbrotArea.FollowTipExtend
public import MandelbrotArea.FollowTipFamily

/-!
# Extending both caps along the tracks of a moving middle
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {a b : ℂ} {γ η ρ ξ : C(I,ℂ)} {F : I × I → ℂ}

public theorem TipSquare.motion (h : TipSquare Mᶜ U V η ξ F)
    (k : CapJoin M U V a b γ η ρ) :
    ∃ α β : I → C(I,ℂ), ∃ t : ∀ u, CapJoin M U V a b (α u) (h.row u) (β u),
      Same M (t 0).path (t 1).path := by
  have l : γ 1 = h.track 0 := k.start.trans (h.start 0).symm
  have r : ρ 1 = h.lastTrack 0 := k.finish.trans (h.start 1).symm
  let α := followTip γ h.track l
  let β := followTip ρ h.lastTrack r
  have t (u : I) : CapJoin M U V a b (α u) (h.row u) (β u) :=
    ⟨k.first.follow l h.first (fun s => h.inside (s,0)) u,
      k.last.follow r h.last (fun s => h.inside (s,1)) u,
      followTip_one l u,followTip_one r u,fun s => h.inside (u,s)⟩
  exact ⟨α,β,t,CapJoin.family t (followTip_cont l) h.cont (followTip_cont r)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
