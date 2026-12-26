module

public import MandelbrotArea.BoxStopPool
public import MandelbrotArea.BoxStopClass
public import MandelbrotArea.BoxStopLoss
public import MandelbrotArea.BoxStopSplit
public import MandelbrotArea.BoxStopArea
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
# Transverse mass reduced to the early prefixes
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
  {b₁ : ℕ}

/-- The only family without a mass estimate consists of bounded-length
prefixes stopped on discovering h₀ distinct new disks. -/
public theorem stopped_budget [Fintype (Lane S)]
    (d : DiskFrames (markSet m x P (8*(m+1))) D χ)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : 2 ≤ m)
    (w : Layered m x P ψ φ s G k (8*(m+1)) D)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0)
    (y : AtStage S x ψ φ s G k (8*(m+1)))
    (e : ∀ i, S.chart i 0 = (quad x)^[i.val] 0)
    (fit : FitsStages δ b₀ δ₀ ε) (small : ε ≤ 1/100)
    (width : ∀ i, B.width i ≤ θ)
    (o : 0 < θ) (r : 0 < h₀) :
    ∃ Z : ℂ → Finset (List C(I,ℂ)), (∀ a ∈ labels m x, (Z a).card ≤ codeLimit (2^8) h₀) ∧
      (∑ l : Lane S, volume.real l.rep.rectangle) ≤
        (m+1 : ℕ) * (21/100*θ + cutoffCost (2^8) h₀ + 44/5*codeLimit (2^8) h₀) +
        S.transverse (earlyCode d h₀ (visitLimit (2^8) h₀) Z) := by
  obtain ⟨Z,u⟩ := base_pool z t c width o r
  have size : ∀ a ∈ labels m x, (Z a).card ≤ codeLimit (2^8) h₀ :=
    fun a h => (u a h).1
  have f := full_code_budget (d := d) z p w t c y e fit small width size
  have g := scan_bound z t c width o r S
  refine ⟨Z,size,?_⟩
  rw [S.total_mass]
  have h := S.split_transverse (P₁ := B.scanLoss x P m h₀ θ)
    (P₂ := fullCode d Z) (R := earlyCode d h₀ (visitLimit (2^8) h₀) Z)
  have q := add_le_add g f
  refine (h ?_).trans ((add_le_add q (le_refl _)).trans_eq ?_)
  · intro L hL
    by_cases n : B.scanLoss x P m h₀ θ L
    · exact Or.inl n
    obtain ⟨⟨_,v,_⟩,a,b,s₁,s₂⟩ := physical_primary z w y e d hL
    exact Or.inr (pool_class z w t c u v s₁ s₂ n)
  · ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
