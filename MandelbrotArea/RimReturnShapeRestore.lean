module

public import MandelbrotArea.RimReturnShapeCuts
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
# Recovering an inverse on arbitrary compact subdisks in the target coordinate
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

public lemma recover (h : Carved c R F β i x) (p : 0 < α) (q : α < 1)
    (l : 0 ≤ β) (k : β ≤ 1/4) (d : 16 * 10^23 * β < (1-α)^2) :
    ∃ φ g, Chart c R i (F ∘ φ) g ∧ g 0 = x ∧ c ∉ g '' disk ∧
      ball 0 α ⊆ φ '' disk := by
  obtain ⟨B,φ,g,a,b,s,z,t,e,h₀,v⟩ := h
  refine ⟨φ,g,e,h₀,v,?_⟩
  have j := covers_disk one_pos p q s.ana z t (by linarith only [d,a.bound l k,b])
  rwa [mul_one] at j

public lemma avoids (b : Chart c R i f g) (h : Chart c R i G ψ)
    (e : ψ 0 = g 0) (w : c ∉ ψ '' disk) (j : f '' disk ⊆ G '' disk) :
    c ∉ g '' disk := by
  let T := invFunOn G disk
  have u : DiskMap G (G '' disk) := DiskMap.of_bij h.target.ana
    ⟨mapsTo_image _ _,h.target.inj,surjOn_image _ _⟩
  have y : T 0 = 0 := by
    simpa only [h.base] using u.bij.invOn_invFunOn.1 origin
  have q (z : ℂ) (m : z ∈ disk) : T (f z) ∈ disk ∧ G (T (f z)) = f z :=
    invFunOn_pos (j (mem_image_of_mem _ m))
  have A : AnalyticOnNhd ℂ (ψ ∘ T ∘ f) disk := by
    intro z m
    exact (h.source.ana _ (q _ m).1).comp (f:=T ∘ f)
      ((u.inverse _ (j (mem_image_of_mem _ m))).comp (b.target.ana _ m))
  have H := align b A (fun z m ↦ (h.solves _ (q z m).1).trans (q z m).2) origin
    (by simp only [comp_apply,b.base,y,e])
  rintro ⟨v,m,d⟩
  exact w ⟨_,(q _ m).1,(H m).trans d⟩

end Shape

/-- Uniform over all target maps. In comparison to circular targets,
the separation needed here concerns the target itself, together with
a fixed guard at zero. -/
public theorem Missing.shape_avoids (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i F f g}, 0 < R → R < δ → Chart c R 0 F F →
      Chart c R i f g → f '' disk ⊆ F '' ball 0 α →
      Shape.Outside c R F i (g 0) → R^2 ≤ dist (g 0) c → c ∉ g '' disk := by
  let β := min (1/4) ((1-α)^2 / 10^26)
  have y := sq_pos_of_pos (sub_pos.mpr q)
  have v : 0 < β := by unfold β;positivity
  have d : 16 * 10^23 * β < (1-α)^2 := by
    linarith only [y,show β ≤ (1-α)^2 / 10^26 from min_le_right _ _]
  obtain ⟨δ,z,h⟩ := a.shape_rim s v
  refine ⟨δ,z,?_⟩
  intro R i F f g b t k l x m e
  have w := Shape.pull (h b t) v.le (min_le_left _ _) b k
    ((l.solves _ origin).trans l.base) m e
  obtain ⟨φ,ψ,A,B,C,D⟩ := Shape.recover w p q v.le (min_le_left _ _) d
  apply Shape.avoids l A B C
  rw [image_comp]
  exact x.trans (image_mono D)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
