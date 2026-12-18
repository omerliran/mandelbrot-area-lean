module

public import MandelbrotArea.RepellingChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bound independent of the return period

Repeat the contraction many times by a multiple of the common period.
The cost of reaching the finite set of seeds can be amortized over all
the annuli. The remaining cost per annulus depends only on the original
map and its repelling orbit.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

@[expose] public def Rate (c : ℂ) (L : ℕ) :=
  ∀ S : Set ℂ, S.Finite → S ⊆ (body c)ᶜ →
    ∃ m : ℕ, ∀ n, ∀ z, (quad c)^[n] z ∈ S → Chain c (m+n*L) z 5

public lemma boundary (e : point c p i = p) (a : 1 < ‖mulAt c p i‖) :
    p ∉ interior (body c) := by
  intro h
  obtain ⟨B,b⟩ := interior_bound h
  obtain ⟨k,l⟩ := pow_unbounded_of_one_lt B a
  have w := b (i*k)
  rw [NeutralCycle.weight_pow e,norm_pow] at w
  exact l.not_ge w

@[expose] public def capacity (m L : ℕ) := 2*(8*(2*(1+2*m*L)))^2

public theorem Arms.bound [Fintype ι] [Nonempty ι] {Y : ι → Set ℂ} {q : ℕ}
    (s : Arms Y p r) (h : c ∈ M) (t : Rate c L) (C : Chart c p m R g)
    (b : Envelope.Family (body c) (⋃ i, Y i)) (v : p ∉ interior (body c))
    (l : r ≤ R) (a : r ≤ 1) (d : 0 < q)
    (u : ∀ i, MapsTo ((quad c)^[q]) (Y i) (Y i)) :
    Fintype.card ι ≤ capacity m L := by
  classical
  obtain ⟨W,w,o,j⟩ := s.seeds h b v
  obtain ⟨B,k⟩ := t W w (fun _ r ↦ (o r).2)
  let N := q*(B+1)
  let n := 2*N
  have A : B+1 ≤ N := Nat.le_mul_of_pos_left _ d
  have E : 0 < N := by omega
  have I (i) : MapsTo ((quad c)^[m*n]) (Y i) (Y i) := by
    rw [show m*n=q*(m*2*(B+1)) by unfold n N; ring,iterate_mul]
    exact (u i).iterate _
  have G := C.preserve l I
  obtain ⟨H,mem,dis⟩ := j _ G
  let len := B+m*n*L
  have Cn (i) : Chain c len (g^[n] (H i)) 5 :=
    k _ _ (by rw [C.equation l (o (mem i)).1]; exact mem i)
  unfold Chain at Cn
  choose F ini last steps using Cn
  have T : ball p r \ body c ⊆ outside Y p r :=
    fun _ j ↦ ⟨j.1,fun d ↦ j.2 (b.sub d)⟩
  have J (i) : F i 0 ∈ outside Y p r := ini i ▸ G.out (T (o (mem i)))
  have U : Distinct (outside Y p r) (fun i ↦ F i 0) := by
    rw [show (fun i ↦ F i 0) = g^[n] ∘ H from funext ini]
    exact dis
  have P : p ∈ body c :=
    b.sub (mem_iUnion.mpr ⟨Classical.arbitrary ι,s.center _⟩)
  have D (i) : Track c p r N len (F i) := by
    refine ⟨s.pos,P,steps i,?_,?_⟩
    · rw [ini]
      apply (C.depth l (o (mem i)).1 n).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show N+1 ≤ n by unfold n; omega)) s.pos.le
    rw [last,dist_eq_norm]
    have r₀ : ‖p‖ ≤ 2 := P 0
    have b₀ := norm_sub_norm_le (5:ℂ) p
    norm_num at b₀
    linarith
  refine budget D T J U E (show 0 < 1+2*m*L by omega) s.pos ?_
  calc
    len ≤ N+m*(2*N)*L := Nat.add_le_add_right (by omega) _
    _ = N*(1+2*m*L) := by ring

end
end MandelbrotArea.Periods.Renorm.Separation
