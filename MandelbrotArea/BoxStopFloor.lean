module

public import MandelbrotArea.BoxStopMain
public import MandelbrotArea.StageMassRect
public import MandelbrotArea.DiskDepthMain
public import MandelbrotArea.DiskCapChosen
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
# A lower bound on mass reaching the first new disks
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

/-- All additive terms here depend only on the stopping count. -/
@[expose] public def earlyCost (h₀ : ℕ) : ℝ :=
  2 * Real.exp π + cutoffCost (2^8) h₀ + 44/5*codeLimit (2^8) h₀

/-- Choose the final layout, disks and frames once, before specifying
the stopping count. Early prefixes must carry the remaining transverse
mass at every base label. -/
public theorem FitsStages.early_mass
    (fit : FitsStages δ b₀ δ₀ (1/100))
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : 2 ≤ m)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0) :
    ∃ S : Layout (Fin (m+1)), AtStage S x ψ φ s G k (8*(m+1)) ∧
      (∀ i, S.chart i 0 = (quad x)^[i.val] 0) ∧
      ∃ _ : Fintype (Lane S), ∃ (D : ℂ → Set ℂ) (χ : ℂ → ℂ → ℂ)
        (d : DiskFrames (markSet m x P (8*(m+1))) D χ),
        Layered m x P ψ φ s G k (8*(m+1)) D ∧
        ∀ h₀ : ℕ, 0 < h₀ → ∃ Z : ℂ → Finset (List C(I,ℂ)),
          (∀ a ∈ labels m x, (Z a).card ≤ codeLimit (2^8) h₀) ∧
          ∀ i, (m+1 : ℕ) * (301/10000*B.width i - earlyCost h₀) ≤
            S.transverse (earlyCode d h₀ (visitLimit (2^8) h₀) Z) := by
  obtain ⟨S,y,e,I₀,_,mass,_⟩ := fit.rectangles (by norm_num) z p t le_rfl
  obtain ⟨D,w⟩ := layered_exists z le_rfl
  obtain ⟨χ,d⟩ := w.layer.frames
  refine ⟨S,y,e,I₀,D,χ,d,w,?_⟩
  intro h₀ r
  obtain ⟨i,_,v⟩ := Finset.univ.exists_max_image B.width Finset.univ_nonempty
  have a : ∀ j, B.width j ≤ B.width i := fun j => v j (Finset.mem_univ _)
  obtain ⟨Z,size,b⟩ := stopped_budget d z p w t c y e fit le_rfl a (B.width_pos i) r
  refine ⟨Z,size,fun j => ?_⟩
  have k : (0 : ℝ) ≤ ((m+1:ℕ):ℝ) := Nat.cast_nonneg _
  have n : (0 : ℝ) ≤ 301/10000 := by norm_num
  have f := mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (a j) n) (le_refl (earlyCost h₀))) k
  apply f.trans
  rw [earlyCost]
  linarith only [(mass i).trans b]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
