module

public import MandelbrotArea.TipCutBasic
import Mathlib.Tactic.FunProp

/-!
# Admissible cuts at both ends of a marked homotopy
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ : C(I,ℂ)} {H : I × I → ℂ}

public theorem tipGood_open (c : Continuous H) (a : IsOpen U) (b : IsOpen V) :
    IsOpen (tipGood H U V) := by
  have l : Continuous leftCut := by unfold leftCut; fun_prop
  have r : Continuous rightCut := by unfold rightCut; fun_prop
  exact (a.preimage (c.comp (continuous_fst.prodMk (l.comp continuous_snd)))).inter
    (b.preimage (c.comp (continuous_fst.prodMk (r.comp continuous_snd))))

public theorem tipGood_mark (p : ∀ u, H (u,0) = x) (q : ∀ u, H (u,1) = y)
    (l : x ∈ U) (r : y ∈ V) (u : I) : (u,0) ∈ tipGood H U V := by
  have a : leftCut 0 = 0 := Subtype.ext (by simp [leftCut])
  have b : rightCut 0 = 1 := Subtype.ext (by simp [rightCut])
  change H (u,leftCut 0) ∈ U ∧ H (u,rightCut 0) ∈ V
  rw [a,b,p,q]
  exact ⟨l,r⟩

public theorem CapJoin.good {u : I} (h : CapJoin M U V x y γ η ρ)
    (p : ∀ t, H (u,t) = h.path t) (s : I) : (u,s) ∈ tipGood H U V := by
  change H (u,leftCut s) ∈ U ∧ H (u,rightCut s) ∈ V
  rw [p,p,leftCut,rightCut,h.left_time,h.right_time]
  exact ⟨h.first.inside s,h.last.inside s⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
