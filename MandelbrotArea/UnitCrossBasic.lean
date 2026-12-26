module

public import MandelbrotArea.RimExistMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A compact terminal excursion in the open strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}
  {X' Y' : Side S}
  {v : I → ℂ} {t t₀ t₁ : I}
  {B : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {k₀ : ℕ}
  {E : Passage S} {d : ℝ} {Z₀ : I → ℂ}

/-- The strip over the opposite interval enlarged by one at each end. -/
@[expose] public def Passage.testBand (E : Passage S) :=
  {z : ℂ | z ∈ band 1 ∧ z.re ∈ Ioo (E.lo-1) (E.hi+1)}

public theorem Passage.test_open (E : Passage S) : IsOpen E.testBand :=
  (band_open 1).inter (isOpen_Ioo.preimage Complex.continuous_re)

public theorem Passage.test_near (E : Passage S) (m : z ∈ band 1)
    (w₀ : w.re ∈ E.base) (h : dist z w < 1) : z ∈ E.testBand := by
  rw [dist_eq_norm] at h
  have b := (Complex.abs_re_le_norm (z-w)).trans_lt h
  rw [Complex.sub_re,abs_lt] at b
  change E.lo < w.re ∧ w.re < E.hi at w₀
  refine ⟨m,?_,?_⟩ <;> linarith

/-- The final excursion of size d stays in the closed ball about its
last point. Everything takes place on a compact interior interval. -/
public theorem final_excursion (p : t₀ < t₁) (h : ContinuousOn Z₀ (Icc t₀ t₁))
    (q : 0 < d) (k : d ≤ dist (Z₀ t₀) (Z₀ t₁)) :
    ∃ s ∈ Ico t₀ t₁, dist (Z₀ s) (Z₀ t₁) = d ∧
      ∀ t ∈ Icc s t₁, dist (Z₀ t) (Z₀ t₁) ≤ d := by
  let F (t : I) := dist (Z₀ t) (Z₀ t₁)
  have c : ContinuousOn F (Icc t₀ t₁) := by
    simp only [F,dist_eq_norm]
    exact (h.sub continuousOn_const).norm
  have a : F t₁ < d := by simpa [F] using q
  have reach (t : I) (m : t ∈ Icc t₀ t₁) (b : d ≤ F t) :
      ∃ r ∈ Icc t t₁, F r = d :=
    intermediate_value_Icc' m.2 (c.mono (Icc_subset_Icc_left m.1)) ⟨a.le,b⟩
  let B := Icc t₀ t₁ ∩ F ⁻¹' {d}
  have co : IsCompact B := (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).isCompact
  have n : B.Nonempty := by
    obtain ⟨t,m,s⟩ := reach t₀ (left_mem_Icc.mpr p.le) k
    exact ⟨t,m,s⟩
  obtain ⟨s,⟨l,e⟩,g⟩ := co.exists_isGreatest n
  change F s = d at e
  refine ⟨s,⟨l.1,lt_of_le_of_ne l.2 (by rintro rfl; exact a.ne e)⟩,e,?_⟩
  intro t m
  by_contra! b
  obtain ⟨r,i,u⟩ := reach t ⟨l.1.trans m.1,m.2⟩ b.le
  have y := g (show r ∈ B from ⟨⟨l.1.trans (m.1.trans i.1),i.2⟩,u⟩)
  have eq := le_antisymm (i.1.trans y) m.1
  exact b.ne (eq ▸ e.symm : d = F t)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
