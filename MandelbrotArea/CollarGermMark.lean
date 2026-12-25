module

public import MandelbrotArea.CollarGermAgree
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing both the source and the principal construction on an overlap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Collar
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {J L : ι → Set ℂ}

/-- The label can be computed in any source which gives the full invariant
set in the marked buffer. This is also usable when the source moves. -/
@[expose] public def Marks (F : ι → ℂ → ℂ) (s : ι) (U : Set ℂ) (u : ι → ℂ) : Prop :=
  ∀ᶠ t in 𝓝 s, ∃ (W : Set ℂ) (H : ℂ ≃ₜ ℂ),
    Principal (F t) W (u t) H ∧ filled (F t) W = filled (F t) U

public lemma cut (j : U ⊆ V) :
    filled f (U ∩ f ⁻¹' V) = filled f U := by
  ext z
  refine ⟨fun i n ↦ (i n).1,fun i n ↦ ⟨i n,?_⟩⟩
  rw [mem_preimage,← iterate_succ_apply' f n]
  exact j (i _)

public lemma marks_cut {u : ι → ℂ}
    (h : ∀ᶠ t in 𝓝 s, U ⊆ L t ∧
      ∃ H : ℂ ≃ₜ ℂ, Principal (F t) (U ∩ F t ⁻¹' L t) (u t) H) :
    Marks F s U u := by
  filter_upwards [h] with t d
  obtain ⟨H,k⟩ := d.2
  exact ⟨_,H,k,cut d.1⟩

public lemma buffer_cut (k : IsCompact (closure U)) (o : IsOpen V) (j : closure U ⊆ V)
    (d : ∀ x ∈ closure U, ContinuousAt (uncurry F) (s,x))
    (i : closure (U ∩ F s ⁻¹' V) ⊆ U) :
    Buffer F s U := by
  refine ⟨k,d,?_⟩
  intro x m h
  have z : ContinuousAt (F s) x :=
    (d _ m).comp (f:=fun y ↦ (s,y)) (continuousAt_const.prodMk continuousAt_id)
  apply i
  rw [inter_comm]
  exact mem_closure_iff_frequently.mpr
    ((mem_closure_iff_frequently.mp m).and_eventually
      (z.eventually (o.eventually_mem (j h))) |>.mono fun _ l ↦ l.symm)

/-- Exact agreement as required for the chart overlap theorem. -/
public theorem same {F G : ℂ → ℂ → ℂ}
    (d : Buffer F 0 U) (e : Buffer G 0 V)
    (o : IsOpen U) (v : IsOpen V) (eq : filled (F 0) U = filled (G 0) V)
    (h : ∀ x ∈ filled (F 0) U, ∀ᶠ p : ℂ × ℂ in 𝓝 (0,x), F p.1 p.2 = G p.1 p.2)
    (i : Marks F 0 U f) (j : Marks G 0 V g) : Overlap.Same f g M := by
  filter_upwards [d.agree e o v eq h,i,j] with t a b c
  obtain ⟨D,H,u,p⟩ := b
  obtain ⟨W,H',l,q⟩ := c
  exact compare u l (p.trans (a.1.trans q.symm)) (by rw [p];exact a.2)

end Collar
end
end MandelbrotArea.Periods.Parapuzzle
