module

public import MandelbrotArea.SurgeryEnergySigned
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
# An incomplete period costs nothing on an aligned band of centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


@[expose] public def aligned (n : ℕ) (H : ↑components) (J : Finset (↑components)) :=
  ∀ G ∈ J, n % period H < period G

@[expose] public def surcharge (n : ℕ) (H : ↑components) (J : Finset (↑components)) :=
  if aligned n H J then 0 else Real.log ((((n%period H:ℕ):ℝ)+1)^3)

public lemma aligned_times
    (e : ∀ G ∈ J, times n H = times n G) : aligned n H J := by
  intro G h
  have k : n / period H = n / period G := by
    have E := e G h
    unfold times at E
    exact_mod_cast E
  have a := period_pos G
  have v := Nat.mod_lt n a
  by_cases q : period H ≤ period G
  · exact (Nat.mod_lt n (period_pos H)).trans_le q
  have y := Nat.mod_add_div n (period G)
  have z := Nat.mod_add_div n (period H)
  rw [k] at z
  have b := Nat.mul_le_mul_right (n/period G) (le_of_not_ge q)
  omega

public lemma signed_equal (x : aligned n H J) (c : ℂ) :
    ∑ G ∈ J.erase H, Layer.term c n H G = ∑ G ∈ J.erase H, pairLog c n H G := by
  apply Finset.sum_congr rfl
  intro G h
  rw [Layer.term,Cluster.weight,Nat.div_eq_of_lt (x G (Finset.mem_erase.mp h).2),Nat.sub_zero]
  rfl

public lemma partition (w : H ∈ J) : I.erase H \ J.erase H = I \ J := by
  ext G
  by_cases y : G = H
  · subst G
    simp [w]
  simp [y]

public lemma split_sum (v : J ⊆ I) (w : H ∈ J) (f : ↑components → ℝ)
    (b : ∀ G, f G ≤ Crowd.charge c n D G) :
    ∑ G ∈ I.erase H, f G ≤ Crowd.total c n D (I \ J) + ∑ G ∈ J.erase H, f G := by
  rw [← Finset.sum_sdiff (Finset.erase_subset_erase H v),partition w]
  exact add_le_add_left (Finset.sum_le_sum (fun G _ ↦ b G)) _

@[expose] public def overhead (c : ℂ) (C : ℝ) (n : ℕ) (R D : ℝ)
    (J : Finset (↑components)) :=
  Layer.loss c C n R D + Crowd.total c n D (Layer.disk c n R \ J)

public lemma band (u : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n) (v : J ⊆ Layer.disk c n R)
    (w : H ∈ J) (t : period H ≤ n) (h : dist c (central H).val ≤ R) :
    times n H * Real.log (dist c (central H).val * jac H) ≤
      Real.log C + overhead c C n R (dist c (central H).val) J + surcharge n H J +
        ∑ G ∈ J.erase H, pairLog c n H G := by
  rw [overhead,surcharge]
  split
  · rename_i e
    have k := split_sum v w _ (Layer.term_le u n H)
    rw [signed_equal e] at k
    have y := Layer.signed u a m t h
    rw [Layer.sum] at y
    linarith only [k,y]
  linarith only [signed u a m t h,split_sum v w _ (pair_le u n H)]

end Energy

end
end MandelbrotArea.Periods.Surgery
