module

public import MandelbrotArea.BoxCodeDiagram
public import MandelbrotArea.BoxCodeEndpoint
public import MandelbrotArea.BoxCodeCover
public import MandelbrotArea.BoxCodePrimary
public import MandelbrotArea.BoxCodeCount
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
# The complete-code mass bound on physical leaves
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
  {h₀ : ℕ} {s₀ : ℝ}

/-- The physical lane family needs no additional diagram, endpoint,
or primary-gap assumption in the full-code estimate. -/
public theorem full_code_budget [Fintype (Lane S)]
    {d : DiskFrames (markSet m x P (8*(m+1))) D χ}
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : 2 ≤ m)
    (w : Layered m x P ψ φ s G k (8*(m+1)) D)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0)
    (y : AtStage S x ψ φ s G k (8*(m+1)))
    (e : ∀ i, S.chart i 0 = (quad x)^[i.val] 0)
    (fit : FitsStages δ b₀ δ₀ ε) (small : ε ≤ 1/100)
    (width : ∀ i, B.width i ≤ θ)
    (size : ∀ a ∈ labels m x, (Z₁ a).card ≤ c₀) :
    S.transverse (fullCode d Z₁) ≤
      (m+1 : ℕ) * (θ/5 + 44/5*c₀) := by
  obtain ⟨K,a,v,i,o,diagram⟩ := marked_diagram z t c
  obtain ⟨U,n,u⟩ := label_pool z.cycle
  obtain ⟨R,r,ends,f⟩ := fixed_pairs z w y e d
  have primary : ∀ L ∈ S.physicalLeaves, PrimaryLeaf d L :=
    fun _ g => (physical_primary z w y e d g).1
  have budget := primary_code_budget z p w t c fit small v i o diagram width primary
    (fun a h => size a ((u a).mp h)) (fun a h => (u _).mpr (ends a h).1)
    ends n.le r S
  exact (S.transverse_local (fun _ g (h : fullCode d Z₁ _) =>
    h.cover z.cycle g f)).trans budget

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
