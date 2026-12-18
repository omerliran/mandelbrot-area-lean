module

public import MandelbrotArea.RescaleEntry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Counting folds by reducing the terminal time
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts
open Ramified.Landing.FullPull.Gap (entry_inverse price_pos)

@[expose] public def FoldAt (c : ℂ) (n : ℕ) (r : ℝ) (i : ℕ) :=
  i < n ∧ Folds.Encounter c c n r (n-(i+1))

/-- k is the latest visit at radius `bufferFactor*r` before the endpoint. -/
public structure CutAt (c : ℂ) (n : ℕ) (r : ℝ) (k : ℕ) : Prop where
  early : k < n
  enters : ‖critical k c‖ < bufferFactor*r
  clear : ∀ h, k < h → h < n → bufferFactor*r ≤ ‖critical h c‖

public lemma FoldAt.before (s : c ∉ attracting) (v : FoldAt c n r i)
    (p : 0 < r) (e : ‖critical n c‖ < r) :
    ∃ k, i ≤ k ∧ k < n ∧ ‖critical k c‖ < bufferFactor*r := by
  by_contra! d
  have u := v.1
  have h : Backward.Clear c (critical i c) (n-i) (bufferFactor*r) := by
    intro y b
    rw [critical_eq,← iterate_add_apply,← critical_eq]
    exact d _ (by omega) (by omega)
  have f : (quad c)^[n-i] (critical i c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel u.le,← critical_eq]
  have b : r < bufferFactor*r := lt_mul_of_one_lt_left p (by linarith only [buffer_large])
  have w := entry_inverse h (p.trans b) (by rw [f]; exact e.trans b)
    (fun _ _ z ↦ s (mem_iUnion.mpr ⟨_,z⟩))
  rw [f] at w
  have z := room p e
  apply no_fold (m:=n-(i+1)) (R:=(bufferFactor*r-‖critical n c‖) /
      (4*Ramified.Landing.FullPull.Gap.price)) _ _ v.2
  · rw [show n-(n-(i+1)+1)=i by omega,show n-(i+1)+1=n-i by omega]
    exact w
  linarith only [z,e,p]

public lemma CutAt.follows (u : CutAt c n r k) (s : c ∉ attracting)
    (v : FoldAt c n r i) (p : 0 < r) (e : ‖critical n c‖ < r) : i ≤ k := by
  obtain ⟨m,b,z,t⟩ := v.before s p e
  exact b.trans (le_of_not_gt (fun l ↦ t.not_ge (u.clear _ l z)))

public theorem CutAt.reduce (u : CutAt c n r k) (s : c ∉ attracting)
    (v : FoldAt c n r i) (p : 0 < r) (t : i < k) :
    FoldAt c k (2*bufferFactor*r) i := by
  obtain ⟨_,_,U,h,d,w,b⟩ := v
  rw [show n-(n-(i+1))=i+1 by have := u.early; omega] at w
  have g := u.early
  refine ⟨t,by omega,U,h,d,by rwa [show k-(k-(i+1))=i+1 by omega],?_⟩
  let V := (quad c)^[k-(i+1)] '' U
  have a : IsPreconnected V := h.image _ ((iterate_entire _ _).continuousOn.mono (subset_univ _))
  have y : critical k c ∈ V := by
    refine ⟨_,w,?_⟩
    rw [← iterate_add_apply,Nat.sub_add_cancel t,← critical_eq]
  have z : MapsTo ((quad c)^[n-k-1+1]) V (ball 0 r) := by
    rintro _ ⟨x,v,rfl⟩
    rw [← iterate_add_apply,show n-k-1+1+(k-(i+1))=n-(i+1) by omega]
    exact b v
  have o := entry_piece s p a y u.enters.le (m:=n-k-1) (by
    intro j l
    rw [critical_eq,← iterate_add_apply,← critical_eq]
    exact u.clear _ (by omega) (by omega)) z
  exact fun _ e ↦ o (mem_image_of_mem _ e)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
