module

public import MandelbrotArea.TransverseCoverChain
public import MandelbrotArea.LittleBoundaryConstant
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Choose

/-!
# Pullback under local interpolation data
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex
namespace Overlap

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}
/-- The data along a path may be given locally with entirely different
extensions away from the selected locus. -/
@[expose] public def Covered (f : ℂ → ℂ) (X E : Set ℂ) (x : ℂ) : Prop :=
  ∃ (F : ℂ → ℂ → ℂ) (S : Set ℂ), Chain F S E (f x) ∧
    (0:ℂ) ∈ S ∧ (1:ℂ) ∈ S ∧ Represents (F 0) E f X x ∧
      ∀ᶠ t in 𝓝 (0:ℂ), F 1 t ∈ E → F 1 t = f x+t

public lemma of_single (l : Interpolates f X E x) : Covered f X E x := by
  obtain ⟨G,U,V,d,k,o,j,b,h⟩ := l
  refine ⟨G,U,⟨k,?_⟩,o,j,b,h⟩
  exact fun s m ↦ ⟨G,U,V,m,d,k,fun _ _ ↦
    Eventually.of_forall fun _ ↦ ⟨Iff.rfl,fun _ ↦ rfl⟩⟩

public lemma Covered.value (l : Covered f X E x) : f x ∈ E := by
  obtain ⟨_,_,a,o,_⟩ := l
  obtain ⟨_,_,_,_,p⟩ := a.cover _ o
  exact p.axis.value

public lemma Covered.punctured (l : Covered f X E x)
    (h : ¬∀ᶠ y in 𝓝 x, y ∈ X ∧ f y = f x) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ X → LocalInj f X y := by
  obtain ⟨_,_,a,o,_,b,_⟩ := l
  obtain ⟨_,_,_,i,p⟩ := a.cover _ o
  exact p.axis.punctured_selected i ((p.agree _ i).symm.represent b) h

public lemma Covered.null_at (l : Covered f X E x)
    (g : LocalInj f X x) (m : T ⊆ E) (n : volume T = 0) :
    ∃ D ∈ 𝓝 x, volume (D ∩ (X ∩ f ⁻¹' T)) = 0 := by
  obtain ⟨_,_,a,o,j,b,t⟩ := l
  exact b.from_null (a.transfer m j (translated t m n) o (b.to_slice g))

public theorem pullback (l : ∀ x ∈ X, Covered f X E x)
    (h : ∀ x ∈ X, ¬∀ᶠ y in 𝓝 x, y ∈ X ∧ f y = f x)
    (n : volume T = 0) : volume (X ∩ f ⁻¹' T) = 0 :=
  selected_null (E:=E) (fun _ e ↦ (l _ e).value)
    (countable_not_localInj (fun _ t ↦ (l _ t).punctured (h _ t)))
    (fun _ e k _ b v ↦ (l _ e).null_at k b v) n

/-- The local interpolation criterion applied to a fixed isolated
quadratic return, using the exclusion of constant disks. -/
public theorem principal_pullback (p : 0 < n) (o : IsOpen U) (v : IsOpen V)
    (j : closure U ⊆ V) (s : ∀ c ∈ X, Rim.Straight n U V c (f c))
    (l : ∀ c ∈ X, Covered f X M c) (b : volume T = 0) :
    volume (X ∩ f ⁻¹' T) = 0 := by
  apply pullback l _ b
  intro x _ i
  apply Rim.no_constant (a:=x) (w:=f x) p o v j
  filter_upwards [i] with y q
  rw [← q.2]
  exact s y q.1

end Overlap
end
end MandelbrotArea.Periods.Parapuzzle
