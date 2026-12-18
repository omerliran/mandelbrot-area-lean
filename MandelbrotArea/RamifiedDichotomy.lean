module

public import MandelbrotArea.RamifiedRivals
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
# An alternative for every infinite tower at arbitrarily small scales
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

open Contraction.Carve

@[expose] public def Pair (c z : ℂ) (n N : ℕ) (ε : ℝ) :=
  ∃ H : ↑components, Stops c z n H ∧ N < period H ∧ (N:ℝ) < score c H ∧
    ∃ G : ↑components, N < period G ∧ (N:ℝ) < score c G ∧ (period G + N < period H ∨
      (period G = 2*period H ∧ 2*period H + N < n)) ∧
      dist (central G).val (central H).val < ε*dist c (central H).val

public theorem late (s : InfiniteReturns c) (k : ¬Ample c) (N : ℕ)
    (α : 0 < A) (β : 1 ≤ B) (v : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z}, 0 < n → ‖z‖ < δ → Slow c z n A B →
      Pair c z n N ε := by
  have p : 0 < (N:ℝ)+1 := by positivity
  have t : {H | score c H ≤ (N:ℝ)+1}.Finite :=
    not_infinite.mp (fun h ↦ k (infinite_scores p h))
  obtain ⟨d,d₀,g⟩ := avoid s ((finite N).union t)
  have e := lt_min d₀ v
  obtain ⟨δ,p,r⟩ := competing_gap s k α β e N
  refine ⟨min d δ,lt_min d₀ p,?_⟩
  intro n z j m u
  obtain ⟨H,l⟩ := stops s j u.1
  obtain ⟨m₀,m₁⟩ := lt_min_iff.mp m
  have f := g u.1 m₀ l
  have y := f H (by rw [dist_self]; exact mul_pos d₀ (center_dist_pos s.exceptional_mem.2 _))
  have a (H) (x : H ∉ {H : ↑components | period H ≤ N} ∪ {H | score c H ≤ (N:ℝ)+1}) :
      N < period H ∧ (N:ℝ) < score c H := by
    have v : (N:ℝ)+1 < score c H := lt_of_not_ge (fun e ↦ x (.inr e))
    exact ⟨lt_of_not_ge (fun e ↦ x (.inl e)),by linarith only [v]⟩
  obtain ⟨G,x,w⟩ := r m₁ u l
  have o := f G (w.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg))
  exact ⟨H,l,(a H y).1,(a H y).2,G,(a G o).1,(a G o).2,x,
    w.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)⟩

public theorem sufficient (s : InfiniteReturns c) (N : ℕ)
    (α : 0 < A) (β : 1 ≤ B) (v : 0 < ε)
    (h : ∀ δ : ℝ, 0 < δ → ∃ n z H, ‖z‖ < δ ∧ Slow c z n A B ∧ Stops c z n H ∧
      n ≤ 2*period H + N ∧ clear (central H).val (ε*dist c (central H).val) (period H-1-N)) :
    Ample c := by
  by_contra k
  obtain ⟨δ,p,w⟩ := much_shorter s k α β v N
  obtain ⟨n,z,H,r,t,y,i,l⟩ := h δ p
  obtain ⟨G,u,m⟩ := w r t y i
  exact m.not_ge (smaller_dist_offset l u)

public theorem record (s : InfiniteReturns c) (k : ¬Ample c) (N : ℕ)
    (α : 0 < A) (v : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (∃ n z, First c z n ∧ ‖z‖ < δ) ∧
      ∀ {n : ℕ} {z}, First c z n → ‖z‖ < δ →
        A < ‖mulAt c z n‖ ∨ Pair c z n N ε := by
  obtain ⟨δ,p,h⟩ := late s k N α le_rfl v
  exact ⟨δ,p,first s p,fun l d ↦ or_iff_not_imp_left.mpr fun m ↦
    h l.1 d ⟨l.2.1,l.ok,le_of_not_gt m⟩⟩

public theorem alternative :
    ∃ κ β L u K : ℝ, 0 < κ ∧ 0 < β ∧ 0 < L ∧ 0 < u ∧ 0 < K ∧
      ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ → ∀ (N m : ℕ) (r ε : ℝ),
        0 < r → r ≤ 1 → 0 < ε →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ Sample c i κ β L ∧
        ∃ g, Paired c i u K g ∧
          (Ample c ∨ Nearby c i m r ∨ (‖g 0‖ < δ ∧ Pair c (g 0) (i+1) N ε)) := by
  obtain ⟨κ,β,L,u,K,o,b,l,a,p,w⟩ := samples
  refine ⟨κ,β,L,u,K,o,b,l,a,p,?_⟩
  intro c s δ d N m r ε z t v
  by_cases k : Ample c
  · refine (w c s δ d).mono ?_
    rintro i ⟨y,h,g,j⟩
    exact ⟨y,h,g,j,.inl k⟩
  let η := r/64^m
  have e : 0 < η := by unfold η; positivity
  obtain ⟨A,B,α,β',h⟩ := sample_slow o b a e K
  obtain ⟨D,y,j⟩ := late s k N α β' v
  let P := max 1 (cap u K η)
  have q : 1 ≤ P := le_max_left _ _
  have r' : 0 < P := one_pos.trans_le q
  let T := min D δ
  have d' : 0 < T := lt_min y d
  refine (w c s (T/√P) (by positivity)).mono ?_
  rintro i ⟨l,m₀,g,k'⟩
  have f : T/√P ≤ δ := (div_le_self d'.le (Real.one_le_sqrt.mpr q)).trans (min_le_right _ _)
  refine ⟨l.trans_le f,m₀,g,k',.inr ?_⟩
  rcases le_total ‖dyn c (i+1)‖ η with a'|a'
  · exact .inl (earlier s m i t ((le_div_iff₀' (by positivity : 0 < (64:ℝ)^m)).mp a'))
  obtain ⟨_,_,x,_⟩ := size_parts (norm_pos_iff.mpr (s.no_center i))
    ((k'.growth a e a').trans (le_max_right 1 _))
  have r₀ : ‖g 0‖ < T := by
    apply lt_of_pow_lt_pow_left₀ 2 d'.le
    have i' := pow_lt_pow_left₀ ((lt_div_iff₀ (by positivity : 0 < √P)).mp l)
      (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow,Real.sq_sqrt r'.le,mul_comm] at i'
    exact x.trans_lt i'
  exact .inr ⟨r₀.trans_le (min_le_right _ _),j (Nat.succ_pos _)
    (r₀.trans_le (min_le_left _ _)) (h s m₀.toGuarded k' a')⟩

end
end MandelbrotArea.Periods.Ramified
