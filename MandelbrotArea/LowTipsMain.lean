module

public import MandelbrotArea.LowTipsSlide
public import MandelbrotArea.LowTipsMotion
public import MandelbrotArea.LowTipsChange
public import MandelbrotArea.LowTipsRadial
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
# A fixed pair of lifted ends determines a marked path class
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y z : ℂ} {f g : ℂ → ℂ}
  {γ η ρ τ α β ξ : C(I,ℂ)} {Idx : Type} {S : Layout Idx} {X Y X' Y' : Side S} {r s : ℝ}
  {G H : ℂ → ℂ} {v w : C(I,ℂ)}

/-- Any two lifted middles can be joined inside the disk with the two
tips remaining in the specified low bands. -/
public theorem LowTips.joined (h : LowTips X Y r v) (k : LowTips X Y r w) (a : r ≤ 1) :
    JoinedIn {v | LowTips X Y r v} v w := by
  obtain ⟨F,c,b,e,l,n,m⟩ := h.slide k a
  exact h.line.trans ((low_square F c b e l n m).trans k.line.symm)

/-- Every ordered pair admits a witness at each positive admissible height. -/
public theorem CapProjection.witness (h : CapProjection M U V x y G X Y r) (p : 0 < r) :
    ∃ τ, CapWitness M U V x y G X Y r τ := by
  obtain ⟨_,k⟩ := low_tips_exist X Y p
  exact h.has_witness k

/-- For a fixed physical projection, the ordered pair of lifted ends
determines a single marked homotopy class. -/
public theorem CapProjection.same (h : CapProjection M U V x y G X Y r) (a : r ≤ 1)
    (l : CapWitness M U V x y G X Y r τ) (k : CapWitness M U V x y G X Y r ξ) :
    Same M τ ξ := by
  obtain ⟨γ,η,ρ,v,A,b,p,i⟩ := l
  obtain ⟨γ',η',ρ',w,B,e,q,j⟩ := k
  obtain ⟨P,wP⟩ := b.joined e a
  have m (u : I) : LowTips X Y r (P u) := wP u
  obtain ⟨f,d⟩ := h.left
  obtain ⟨g,d'⟩ := h.right
  have c : Continuous (fun z : I × I => P z.1 z.2) :=
    continuous_eval.comp ((P.continuous.comp continuous_fst).prodMk continuous_snd)
  refine i.trans (Same.trans ?_ j.symm)
  refine A.moving B d d' (fun z => G (P z.1 z.2))
    (h.cont.comp_continuous c (fun z => (m z.1).inside z.2)) ?_ ?_
    (fun u => h.first (m u).left) (fun u => h.last (m u).right)
    (fun z => h.miss _ ((m z.1).inside z.2))
  · intro t
    rw [P.source,p]
  · intro t
    rw [P.target,q]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
