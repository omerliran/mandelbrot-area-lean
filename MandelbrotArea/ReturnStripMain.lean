module

public import MandelbrotArea.ReturnStripSign
public import MandelbrotArea.ReturnStripNear
public import MandelbrotArea.ReturnStripPeriodic
public import MandelbrotArea.ReturnStripSelect
public import MandelbrotArea.ReturnStripAgree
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
# One turn exchanges the two physical inverse branches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {m n k u i j : ℕ} {x a z y : ℂ} {ψ φ : ℂ → ℂ}
  {δ h s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))} {K U V D W : Set ℂ} {H F Q : ℂ → ℂ}
  {α β : ℂ → ℂ} {t : ℝ} {g : ℂ → ℂ}
  {f : ℂ → ℂ} {w : ℂ}

public theorem ReturnPair.lift (p : ReturnPair S x K h)
    (a₀ : 0 < h) (l : h < 1/2) : ∃ H g, ReturnStrip S x K h H g := by
  obtain ⟨H,d⟩ := p.inverse a₀ l
  obtain ⟨z,i⟩ := (band_connected a₀).nonempty
  obtain ⟨g,v,q⟩ := p.select d i l
  exact ⟨H,g,p,d,a₀,l,v,p.agree d v i l q⟩

public theorem ReturnStrip.turns (d : ReturnStrip S x K h H g)
    (a₀ : z ∈ band (1/2)) (b₀ : y ∈ band (1/2))
    (e : g z = g y) :
    ∃ n : ℤ, z = y + (n:ℂ)*(S.width 0:ℂ) := by
  apply (S.fibers 0 a₀ b₀).mp
  rw [← d.over.over _ (band_thin (half_lt_self one_pos).le a₀),
    ← d.over.over _ (band_thin (half_lt_self one_pos).le b₀),e]

public theorem ReturnStrip.chart (d : ReturnStrip S x K h H g)
    (c : ∃ Q, ClosedChart Q K)
    (p : ∀ z ∈ band 1, g (z+S.width 0) = g z) :
    StripEnd g K (S.width 0) := by
  have t : StripShift g 1 (S.width 0) 0 := by
    refine ⟨S.width_pos 0,d.over.map.reg,?_⟩
    intro z j
    rw [p z j,Complex.ofReal_zero,add_zero]
  refine ⟨c,S.width_pos 0,d.over.map.reg,d.over.map.ne,fun _ j => d.misses j,p,d.near,?_⟩
  intro z y i j
  refine ⟨d.turns i j,?_⟩
  rintro ⟨n,rfl⟩
  simpa using t.int_step (band_thin (half_lt_self one_pos).le j) n

/-- A single turn exchanges the two preimages. Otherwise a lower
band would fill a neighborhood of the symmetric piece on a single
sheet. Its negative would have to enter that same band. -/
public theorem ReturnStrip.switch (d : ReturnStrip S x K h H g)
    (c : ∃ Q, ClosedChart Q K) :
    ∀ z ∈ band 1, g (z+S.width 0) = -g z := by
  rcases d.sign d.periodic with p|p
  · exfalso
    have b := d.chart c p
    have symm (x₀ : ℂ) (i : x₀ ∈ K) : -x₀ ∈ K := by
      rw [← d.pair.full,mem_preimage,quad_even]
      exact mem_image_of_mem _ i
    obtain ⟨δ,a,q⟩ := d.near (Neg.neg ⁻¹' filledStrip g K h)
      ((b.domain d.pos d.small).1.preimage continuous_neg) (fun y j => .inl (symm y j))
    obtain ⟨z,t⟩ := (band_connected (lt_min a d.pos)).nonempty
    have u := band_thin (min_le_right _ _) t
    have w := band_thin (d.small.trans (half_lt_self one_pos)).le u
    have e : -g z ∈ filledStrip g K h := q (band_thin (min_le_left _ _) t)
    rcases e with l|⟨y,v,k⟩
    · exact d.misses w (by simpa only [neg_neg] using symm _ l)
    have f : S.strip 0 y = S.strip 0 z := by
      rw [← d.over.over _ (band_thin (d.small.trans (half_lt_self one_pos)).le v),
        ← d.over.over _ w,k,iterate_succ_apply,iterate_succ_apply,quad_even]
    obtain ⟨n,rfl⟩ := (S.fibers 0 (band_thin d.small.le v) (band_thin d.small.le u)).mp f
    rw [b.periodic w n] at k
    exact d.nonzero w (neg_eq_self.mp k.symm)
  exact p

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
