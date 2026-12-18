module

public import MandelbrotArea.RescalePassageProject
public import MandelbrotArea.SolidIntersections
public import MandelbrotArea.SolidExterior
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
# Intersecting a connected set with a closed region along a connected boundary
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace ClusterPath
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S V W : Set ℂ}

public lemma trim (s : IsPreconnected S) (p : IsClosed V)
    (g : IsPreconnected W) (i : W ⊆ S ∩ V)
    (j : S ∩ frontier V ⊆ W) : IsPreconnected (S ∩ V) := by
  apply isPreconnected_closed_iff.mpr
  rintro A B a b l ⟨x,m,h⟩ ⟨y,n,k⟩
  by_contra z
  have step (A B : Set ℂ) (a : IsClosed A) (b : IsClosed B)
      (l : S ∩ V ⊆ A ∪ B) (u : (S ∩ V ∩ A).Nonempty) (v : (S ∩ V ∩ B).Nonempty)
      (e : ¬(S ∩ V ∩ (A ∩ B)).Nonempty) : (W ∩ A).Nonempty := by
    have H : S ⊆ V ∩ A ∪ (V ∩ B ∪ closure Vᶜ) := by
      intro x m
      by_cases t : x ∈ V
      · exact (l ⟨m,t⟩).elim (fun q ↦ Or.inl ⟨t,q⟩) fun q ↦ Or.inr (Or.inl ⟨t,q⟩)
      exact Or.inr (Or.inr (subset_closure t))
    obtain ⟨x,⟨m,t⟩,q⟩ := u
    obtain ⟨y,⟨n,r⟩,d⟩ := v
    obtain ⟨w,o,⟨f,h⟩,F⟩ := isPreconnected_closed_iff.mp s _ _ (p.inter a)
      ((p.inter b).union isClosed_closure) H ⟨x,m,t,q⟩ ⟨y,n,Or.inl ⟨r,d⟩⟩
    refine ⟨w,j ⟨o,subset_closure f,?_⟩,h⟩
    rw [closure_compl] at F
    exact F.resolve_left fun v ↦ e ⟨w,⟨o,f⟩,h,v.2⟩
  have H := step _ _ a b l ⟨x,m,h⟩ ⟨y,n,k⟩ z
  have J := step _ _ b a (by rwa [union_comm]) ⟨y,n,k⟩ ⟨x,m,h⟩ (by rwa [inter_comm B A])
  obtain ⟨w,t,f⟩ := isPreconnected_closed_iff.mp g _ _ a b (i.trans l) H J
  exact z ⟨w,i t,f⟩

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
