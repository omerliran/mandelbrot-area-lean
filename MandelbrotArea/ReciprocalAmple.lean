module

public import MandelbrotArea.ReciprocalWitness
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage from variation or fourth powers of normalized orbit displacement
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits Rigidity
open scoped ComplexConjugate

@[expose] public def power (a c z : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ‖sqDisplacement a c z n i‖^2

/-- The initial point z is free. It can be c or a preimage of zero. -/
@[expose] public def Witness (a c z : ℂ) (n : ℕ) (B : ℝ) :=
  FirstHit a n ∧ ends a c z n ≤ B ∧
    (2*variation (sqDisplacement a c z n) n ≤ B ∨
     2*variation (phase a) n * power a c z n ≤ B^2)

public theorem Witness.bound (p : 0 < B) (h : Witness a c z n B) :
    ∃ G : ↑components, period G = n+1 ∧ (central G).val = a ∧
      Periods.score c G ≤ (4*B)^2 := by
  have y : ‖term a c z n‖ ≤ B := by
    rcases h.2.2 with q|q
    · exact (term_bound h.1).trans q
    apply le_of_sq_le_sq _ p.le
    have b := center_squares h.1
    rw [mul_right_comm] at b
    exact (fourth_power h.1 b).trans q
  rw [show 4*B = 2*(B+B) by ring]
  exact score h.1 (add_le_add h.2.1 y)

public theorem from_witnesses (p : 0 < B)
    (h : ∃ᶠ n in atTop, ∃ a z, Witness a c z n B) : Ample c := by
  obtain ⟨q,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  have s (i) : ∃ G : ↑components, period G = q i+1 ∧ Periods.score c G ≤ (4*B)^2 := by
    obtain ⟨_,_,e⟩ := t i
    obtain ⟨G,d,_,v⟩ := e.bound p
    exact ⟨G,d,v⟩
  choose U j l using s
  have i : Injective U := fun _ _ e ↦
    m.injective (Nat.succ.inj ((j _).symm.trans ((congrArg period e).trans (j _))))
  exact ample_of_scores U i (K:=(4*B)^2) (by positivity)
    fun k ↦ (l k).trans (le_mul_of_one_le_right (by positivity) (by simp))

public theorem witness_obstruction (f : ¬ Ample c) (p : 0 < B) :
    ∀ᶠ n in atTop, ∀ a z, FirstHit a n → ends a c z n ≤ B →
      B < 2*variation (sqDisplacement a c z n) n ∧
      B^2 < 2*variation (phase a) n * power a c z n := by
  have d := not_frequently.mp fun h ↦ f (from_witnesses p h)
  filter_upwards [d] with n y a z h l
  exact ⟨lt_of_not_ge fun v ↦ y ⟨a,z,h,l,Or.inl v⟩,lt_of_not_ge fun v ↦ y ⟨a,z,h,l,Or.inr v⟩⟩

public lemma real_witness {t : ℝ} (h : FirstHit t n) (u : ends t c z n ≤ B)
    (w : 2 * power t c z n ≤ B^2) : Witness t c z n B := by
  refine ⟨h,u,Or.inr ?_⟩
  rcases n with _|n
  · simp [power,sq_nonneg]
  have v (i) (p : i < n+1) : phase t i = 1 := by
    have a : coeff t i ≠ 0 := div_ne_zero (Return.dyn_before h.regular p.le)
      (mul_ne_zero two_ne_zero (h.earlier i p))
    have d : conj (coeff t i) = coeff t i := by
      rw [coeff,← RealBounds.coe_dyn,RealBounds.crit_Q]
      simp [map_ofNat]
    rw [phase,d,div_self a]
  have e : variation (phase t) (n+1) = 1 := by
    rw [variation,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
    · simp [v _ (Nat.succ_pos _)]
    intro i l o
    have k := Finset.mem_range.mp l
    simp only [o,↓reduceIte]
    rw [v _ k,v _ (by omega : i-1 < n+1),sub_self,norm_zero]
  rwa [e,mul_one]

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
