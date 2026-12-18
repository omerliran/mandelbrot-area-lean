module

public import MandelbrotArea.RimReturnPackets
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Square roots on unions of disks with connected overlaps
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Shape

variable {U V W H P Q : Set ℂ}

public structure Patch (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  root : ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f U → (∀ x ∈ U, f x ≠ 0) →
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ x ∈ U, f x = (g x)^2

public lemma disk_patch (z : ℂ) (r : ℝ) : Patch (ball z r) := by
  refine ⟨isOpen_ball,?_⟩
  intro f p q
  obtain ⟨g,h,_,e⟩ := p.exists_root q (n:=2) (by decide)
  exact ⟨g,h,e⟩

public lemma Patch.choose (p : Patch U) (a : AnalyticOnNhd ℂ f U)
    (b : ∀ x ∈ U, f x ≠ 0) (m : z ∈ U) (e : f z = v^2) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ g z = v ∧ ∀ x ∈ U, f x = (g x)^2 := by
  obtain ⟨g,d,h⟩ := p.root a b
  rcases eq_or_eq_neg_of_sq_eq_sq v (g z) (e.symm.trans (h _ m)) with j|j
  · exact ⟨_,d,j.symm,h⟩
  exact ⟨-g,d.neg,j.symm,fun x l ↦ by rw [Pi.neg_apply,neg_sq];exact h _ l⟩

private lemma agree (a : IsOpen U) (u : IsPreconnected U)
    (b : AnalyticOnNhd ℂ g U) (d : AnalyticOnNhd ℂ G U)
    (h : ∀ x ∈ U, (G x)^2 = (g x)^2) (m : z ∈ U)
    (e : G z = g z) (q : g z ≠ 0) :
    EqOn G g U := by
  apply d.eqOn_of_preconnected_of_eventuallyEq b u m
  have t : G z ≠ -g z := by rw [e];exact neg_ne_self.mpr q |>.symm
  have j := ((d _ m).continuousAt.add (b _ m).continuousAt)
  have T : G z + g z ≠ 0 := fun h ↦ t (eq_neg_of_add_eq_zero_left h)
  filter_upwards [a.mem_nhds m,j.eventually (isOpen_ne.mem_nhds T)] with x l w
  exact (eq_or_eq_neg_of_sq_eq_sq (G x) (g x) (h x l)).resolve_right
    (fun h ↦ w (show G x + g x = 0 by rw [h,neg_add_cancel]))

public lemma Patch.merge (p : Patch U) (q : Patch V)
    (k : IsPreconnected (U ∩ V)) (l : (U ∩ V).Nonempty) : Patch (U ∪ V) := by
  classical
  refine ⟨p.isOpen.union q.isOpen,?_⟩
  intro f a b
  obtain ⟨z,m⟩ := l
  have d (x) (h : x ∈ U) := b x (Or.inl h)
  obtain ⟨g,y,H⟩ := p.root (a.mono subset_union_left) d
  obtain ⟨G,Y,e,E⟩ := q.choose (a.mono subset_union_right)
    (fun x h ↦ b x (Or.inr h)) m.2 (H z m.1)
  have A : EqOn G g (U ∩ V) := agree (p.isOpen.inter q.isOpen) k
    (y.mono inter_subset_left) (Y.mono inter_subset_right)
    (fun x h ↦ (E _ h.2).symm.trans (H _ h.1)) m e (fun w ↦ d _ m.1
      (by rw [H _ m.1,w];norm_num))
  let F := fun x ↦ if x ∈ U then g x else G x
  have L : EqOn F g U := fun _ h ↦ ite_eq_left h
  have R : EqOn F G V := by
    intro x h
    by_cases l : x ∈ U
    · exact (L l).trans (A ⟨l,h⟩).symm
    exact ite_eq_right l
  refine ⟨F,?_,?_⟩
  · rintro x (h|h)
    · exact (y _ h).congr (by filter_upwards [p.isOpen.mem_nhds h] with w i using (L i).symm)
    exact (Y _ h).congr (by filter_upwards [q.isOpen.mem_nhds h] with w i using (R i).symm)
  rintro x (h|h)
  · rw [L h];exact H _ h
  rw [R h];exact E _ h

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
