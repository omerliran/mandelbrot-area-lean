module

public import MandelbrotArea.SingleTestOne
public import MandelbrotArea.SingleTestMatch
public import MandelbrotArea.SingleTestSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The exact cost bound for one marked class of actual segments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H Q : ℂ → ℂ} {V : ℂ → ℝ} {F : Λ → ℂ → ℂ}
  {A D : Set ℂ} {J : Set ℝ} {a b s t k d : ℝ} {z y : ℂ}
  {r : ℝ} {W : ℂ → ℝ} {v : I → ℂ} {X' Y Y' : Side S} {g R : ℂ → ℂ}
  {ξ η τ : C(I,ℂ)} {L : ℝ → ℂ} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}
  {B : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ}
  {b₀ : Sizes} {n u k₀ : ℕ} {δ : ℝ}

/-- An actual traversal and its two fixed rim caps, with all inverse
marks kept. There are no lift or conformal metric assumptions here. -/
@[expose] public def CappedRun (S : Layout Idx) (Q : ℂ → ℂ) (L : ℝ → ℂ) (J : Set ℝ)
    (ξ : C(I,ℂ)) : Prop :=
  ∃ (a b : ℝ) (η γ ρ : C(I,ℂ)) (i k : Idx) (y w : ℂ)
    (d : CapJoin (Q ⁻¹' S.marks) (Q ⁻¹' S.island i) (Q ⁻¹' S.island k) y w γ η ρ),
      a ≠ b ∧ J = Ioo (min a b) (max a b) ∧
      (∀ t : I, η t = L (leafTime a b t)) ∧ MapsTo (Q ∘ η) (Ioo 0 1) S.region ∧
      Q y ∈ S.marks ∧ Q w ∈ S.marks ∧ ξ = d.path

/-- Testing one normalized sheet suffices for the entire physical
class of capped runs, including reversals. -/
public theorem CappedRun.tested [Fintype Idx] (E : Passage S)
    (t : CappedRun S (P ∘ quad x)^[j] L J ξ)
    (h : FullClass (P ∘ quad x)^[j] G E.start E.finish r τ)
    (g : PhysicalSheet S (P ∘ quad x)^[j] G)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2)
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (test : StripTest (G ∘ E.start.lift) E.testBand V)
    (rel : Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ ∨
      Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ (backPath ξ)) :
    Tested V L J := by
  obtain ⟨a,b,η,_,_,_,_,_,_,k,ne,rfl,y,m,i,l,rfl⟩ := t
  obtain ⟨R,v,w⟩ := rim_lift_exists c e m
  obtain ⟨_,_,_,_,u,z,f⟩ := w.capped (push_cont x P j) k i l
  exact h.tested E (f (1/4) (by norm_num)) g w u z d p q (by norm_num) c pos e ne y test rel

/-- A common metric for every representative in one physical marked
class on an actual block. The cost is paid just once. -/
public theorem AtStage.single_cost (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (E : Passage B) (g : PhysicalSheet B (P ∘ quad x)^[j] G)
    (f : FullClass (P ∘ quad x)^[j] G E.start E.finish r τ)
    (p : 0 < r) (q : r < 1/2) :
    ∃ V, StripCost V (E.span+2) ∧
      ∀ L J ξ, CappedRun B (P ∘ quad x)^[j] L J ξ →
        (Same ((P ∘ quad x)^[j] ⁻¹' B.marks) τ ξ ∨
        Same ((P ∘ quad x)^[j] ⁻¹' B.marks) τ (backPath ξ)) → Tested V L J := by
  obtain ⟨a,_,b⟩ := h.exterior d e z
  have v := g.change a
  obtain ⟨reg,k⟩ := v.regular b
  have c : Differentiable ℂ (quad x)^[j] :=
    fun z => (iterate_entire x j z (mem_univ _)).differentiableAt
  obtain ⟨V,i,l⟩ := E.physical_test v c reg k
  exact ⟨V,i,fun _ _ _ t => t.tested E f g apart p q d.cycle d.pos e l⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
