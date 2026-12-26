module

public import MandelbrotArea.PairGeometryDistinct
public import MandelbrotArea.PairGeometryLane
public import MandelbrotArea.PairGeometryStage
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

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The complete-code bound from a base diagram and primary gaps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {N : Set ℂ}
  {ε ζ : ℝ}
  {u₁ u₂ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}
  {τ : ℝ} {e : K ⊆ M}
  {W : Set ℂ} {s₁ s₂ : ℝ}
  {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
  {α' β' : ℝ} {a' b' : ℂ} {X : Set C(I,ℂ)}
  {F : Set (ℝ → ℂ)} {a₀ : ℝ}
  {d : DiskFrames (markSet m x P h) D χ} {H : Set (Lane B)}
  {S : Layout (Fin (m+1))} {u₀ : ℕ} {α₀ : Fin (m+1) → ℝ}
  {J₀ : Set ℝ} {θ : ℝ}
  {ι : Type} {V₀ W₀ : ℂ → ℝ} {c₀ : ℕ} {U₀ : Set ℂ}
  {T₀ : ℂ → ℂ} {a₁ : ℂ} {l₀ : Lane S × Bool}
  {x₁ x₂ : ℂ} {p₀ : markSet m x P j ⊆ markSet m x P h}
  {Z : Finset (List C(I,ℂ))} {V₁ : Finset ℂ} {F' : Set (ℝ → ℂ)}
  {Idx : Type} {T₁ : Layout Idx}
  {P₁ P₂ : (ℝ → ℂ) → Prop} {U₁ : Finset ℂ}
  {Z₁ : ℂ → Finset (List C(I,ℂ))} {R₁ : Finset (ℂ × ℂ)}
  {δ₀ : ℝ} {F₀ : Set (ℝ → ℂ)}

/-- All depths use the chosen finest disks. The required base lanes
follow from the short-test alternative at each intermediate stage. -/
public theorem retainedLeaves.family
    {d : DiskFrames (markSet m x P (8*(m+1))) D χ}
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : 2 ≤ m)
    (w : Layered m x P ψ φ s G k (8*(m+1)) D)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0)
    (fit : FitsStages δ b₀ δ₀ ε) (small : ε ≤ 1/100)
    (v : labels m x ⊆ K) (i : (a₀:ℂ) ∉ K)
    (o : Framed (invertAt a₀ '' labels m x) (invertAt a₀ '' K))
    (diagram : Depicts (labels m x) K (B.carried univ)) :
    ∃ H : Set (Lane B), CrossingFamily m x P K a₀ (B.carried H) ∧
      ∀ j ≤ 4*(m+1), projectedGaps d (retainedLeaves d F) j ⊆ B.carried H := by
  refine projectedGaps_family z (t.disjoint_islands z) (AtStage.marks_eq c)
    v i o diagram ?_
  intro j h γ r
  obtain ⟨S,y,e,b⟩ := fit.find_stage z p t c (Nat.sub_le (8*(m+1)) j)
  exact retainedLeaves.base_lane z h le_rfl w y e b small r

/-- The only diagram input here concerns the base layout.
The endpoint test concerns the actual primary gap on each leaf. -/
public theorem primary_code_budget
    {d : DiskFrames (markSet m x P (8*(m+1))) D χ}
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : 2 ≤ m)
    (w : Layered m x P ψ φ s G k (8*(m+1)) D)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0)
    (fit : FitsStages δ b₀ δ₀ ε) (small : ε ≤ 1/100)
    (v : labels m x ⊆ K) (i : (a₀:ℂ) ∉ K)
    (o : Framed (invertAt a₀ '' labels m x) (invertAt a₀ '' K))
    (diagram : Depicts (labels m x) K (B.carried univ))
    (width : ∀ i, B.width i ≤ θ) (primary : ∀ L ∈ F, PrimaryLeaf d L)
    (size : ∀ a ∈ U₁, (Z₁ a).card ≤ c₀)
    (starts : ∀ i ∈ R₁, i.1 ∈ U₁)
    (ends : ∀ i ∈ R₁, i.1 ∈ labels m x ∧ i.2 ∈ labels m x)
    (us : U₁.card ≤ m+1) (rs : (R₁.card : ℝ) ≤ 16/5*(m+1 : ℕ))
    (A : Layout Idx) [Fintype (Lane A)] :
    A.transverse (coveredByCodes d F R₁ Z₁) ≤
      (m+1 : ℕ) * (θ/5 + 44/5*c₀) := by
  obtain ⟨H,fam,sub⟩ := retainedLeaves.family (d := d) (F := F)
    z p w t c fit small v i o diagram
  obtain ⟨S,y,e,b⟩ := fit.find_stage z p t c (Nat.sub_le (8*(m+1)) (4*(m+1)))
  refine coveredByCodes.budget size starts ends ?_ z (by omega) le_rfl w y e
    (y.disjoint_islands z) b small (fun i => (b.width i).2.trans (width i))
    fam (sub _ le_rfl) us rs A
  intro L q r _ ω _ h g
  have vl : L ∈ retainedLeaves d F := ⟨q,r.1,r.2,ω,h,g⟩
  exact ⟨vl,(primary L q).distinct g fam vl (sub 0 (Nat.zero_le _))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
