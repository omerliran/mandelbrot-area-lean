module

public import MandelbrotArea.OriginCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coverage from signed tails and one inverse branch

The tests involve only one polynomial at a time. At every selected
level the proof constructs an exact-period center and controls its score.
The inverse can come from a restriction or directly from a disk.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i : ℕ} {r : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
variable {t R K : ℝ} {g : ℂ → ℂ}

public theorem by_string (h : StringOfDisks c n G) (d : c ≠ G 0 0)
    (b : partialSum c (G 0 0) n ≠ 0) (q : 2 ≤ t)
    (l : 8*‖c-G 0 0‖ ≤ t*scale G 0) (v : 64*sumCost c (G 0 0) n t ≤ 1) :
    ∃ C : ↑components, Periods.period C = n+1 ∧
      score c C ≤ (12*phaseValue c n (G 0 0))^2 := by
  let r := ‖c-G 0 0‖/(t*scale G 0)
  have u := h.positive (Nat.zero_le _)
  have y : 0 < t := by linarith
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr d)
  have j : 0 < r := by unfold r; positivity
  have e : ‖c-G 0 0‖ = t*r*scale G 0 := by unfold r; field_simp
  have w : 2*r*scale G 0 ≤ ‖c-G 0 0‖ := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q j.le) u.le]
  have k : r ≤ 1/8 := (div_le_iff₀ (by positivity : 0 < t*scale G 0)).mpr (by linarith)
  obtain ⟨C,i,a⟩ := (h.passage b j k w e v).center
  have f : 0 ≤ comparison c n G (adjust c n G) r := by
    unfold comparison excursion scale
    positivity
  exact ⟨C,i,a.trans (pow_le_pow_left₀ (by positivity) (by linarith [h.ratio b w]) _)⟩

@[expose] public def Qualified (c z : ℂ) (n : ℕ) (R : ℝ) : Prop :=
  partialSum c z n ≠ 0 ∧ ∃ t : ℝ, 2 ≤ t ∧
    8*‖c-z‖*‖derivative c z n‖ ≤ t*R ∧ 64*sumCost c z n t ≤ 1

public theorem by_inverse (h : CentralInverse c n R g) (d : c ≠ g 0)
    (b : Qualified c (g 0) n R) :
    ∃ C : ↑components, Periods.period C = n+1 ∧
      score c C ≤ (12*phaseValue c n (g 0))^2 := by
  obtain ⟨G,u,k,e⟩ := StringOfDisks.of_inverse h
  rw [← k] at d b ⊢
  obtain ⟨a,t,p,l,v⟩ := b
  rw [← e,u.scale_eq le_rfl] at l
  refine by_string u d a p ?_ v
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (u.landed.nonzero le_rfl))).mp
  linarith

public theorem coverage (p : 0 < K) (b : ∃ᶠ n : ℕ in atTop,
    ∃ R g, CentralInverse c n R g ∧ c ≠ g 0 ∧ Qualified c (g 0) n R ∧ phaseValue c n (g 0) ≤ K) :
    Ample c := by
  obtain ⟨m,i,u⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp b)
  have q (j : ℕ) : ∃ C : ↑components, Periods.period C = m j + 1 ∧ score c C ≤ (12*K)^2 := by
    obtain ⟨_,_,h,d,v,l⟩ := u j
    obtain ⟨C,a,y⟩ := by_inverse h d v
    exact ⟨C,a,y.trans (pow_le_pow_left₀ (by unfold phaseValue; positivity)
      (mul_le_mul_of_nonneg_left l (by norm_num)) _)⟩
  choose C a k using q
  refine ample_of_scores C (fun _ _ e ↦ i.injective
    (Nat.succ.inj ((a _).symm.trans ((congrArg Periods.period e).trans (a _)))))
    (show 0 < (12*K)^2 by positivity) ?_
  exact fun j ↦ (k j).trans (le_mul_of_one_le_right (by positivity) (by simp))

end
end MandelbrotArea.Rigidity.Moving
