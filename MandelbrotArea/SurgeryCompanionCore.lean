module

public import MandelbrotArea.SurgeryCompanionPressure
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# All sufficiently close companions through the original period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Companion

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α : ℝ}


@[expose] public def core (H : ↑components) (A : ℝ) :=
  Circuit.near (central H).val (period H) (A / jac H)

@[expose] public def copies (H : ↑components) (A : ℝ) :=
  ∑ G ∈ (core H A).erase H, ratio H G

public lemma copies_nonneg (H : ↑components) (A : ℝ) : 0 ≤ copies H A :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

public lemma copies_pos (q : G ≠ H) (l : period G ≤ period H)
    (v : dist (central G).val (central H).val * jac H < A) : 1 ≤ copies H A := by
  have b : G ∈ (core H A).erase H := Finset.mem_erase.mpr
    ⟨q,Circuit.mem_near.mpr ⟨l,by rw [dist_comm,le_div_iff₀ (jac_pos H)]; exact v.le⟩⟩
  exact (one l).trans (Finset.single_le_sum (f:=ratio H) (fun G _ ↦ Nat.cast_nonneg _) b)

public theorem old :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c n H}, c ∉ attracting → Cluster.Nearest c n H →
      10^22 ≤ times n H → 1 ≤ copies H A := by
  obtain ⟨B,_,e⟩ := shape
  refine ⟨max 1 B,le_max_left _ _,fun {_ _ _} s h k ↦ ?_⟩
  obtain ⟨G,q,l,v⟩ := e _ (elongated s h k)
  exact copies_pos q l (v.trans_le (le_max_right _ _))

public lemma self (H : ↑components) (a : 1 ≤ A) : H ∈ core H A := by
  have k := one_pos.trans_le a
  exact Circuit.mem_near.mpr ⟨le_rfl,by rw [dist_self]; exact (div_pos k (jac_pos H)).le⟩

public lemma sub (h : Cluster.Nearest c n H)
    (t : dist c (central H).val ≤ R) (w : A ≤ dist c (central H).val * jac H) :
    core H A ⊆ Layer.disk c n R := by
  intro G m
  obtain ⟨l,e⟩ := Circuit.mem_near.mp m
  have k := e.trans ((div_le_iff₀ (jac_pos H)).mpr w)
  exact Circuit.mem_near.mpr ⟨l.trans h.1,by
    linarith only [t,k,dist_triangle c (central H).val (central G).val,dist_nonneg (x:=c)
      (y:=(central H).val)]⟩

end Companion

end
end MandelbrotArea.Periods.Surgery
