module

public import MandelbrotArea.FullPullDifference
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
# A dynamical annulus or a pair of competing centers in parameter space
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

public theorem for_preimages (s : InfiniteReturns c) (h : ¬ Ample c)
    (a : 0 < A) (k : 1 ≤ B) (N : ℕ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z}, 0 < n → ‖z‖ < δ → Slow c z n A B →
      Both c z n N ε := by
  obtain ⟨r,u,f⟩ := late s h N a k e
  obtain ⟨d,v,t⟩ := Ramified.synchronized s h N a e
  refine ⟨min r d,lt_min u v,?_⟩
  intro n z l b y
  obtain ⟨x,w⟩ := lt_min_iff.mp b
  have g := f l x y
  have m : N < n := by
    obtain ⟨H,k,p,_⟩ := g
    exact p.trans_le k.le
  refine ⟨m,g,fun j i ↦ ⟨?_,?_⟩⟩
  · rw [← Ramified.radius_zero]
    exact monotone_radius y.1 s.exceptional_mem.2 (Nat.zero_le _) (i.trans_lt m)
  exact (monotone_radius y.1 s.exceptional_mem.2 i m).trans (t m y.1 w y.2.2)


/-- If no bounded preimage is produced by the stop, its critical
value must be close to the edge of the larger disk. -/
public theorem competition (s : InfiniteReturns c) (k : ¬Ample c)
    (p : 0 < τ) (b : τ ≤ 1/8) (l : 1 ≤ L) (u : 0 ≤ r) (v : r < 1)
    (N : ℕ) (a : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n S R d}, Contraction.First c R τ n S → R < δ →
      d ≤ L*R → R ≤ d*r →
      ∃ i g, Stop c S n i d g ∧
        ((i < n ∧ d*r < ‖critical i c‖ ∧ ‖critical i c‖ < d) ∨
        (‖critical i c‖ ≤ d*r ∧ ∃ z, quad c z = g 0 ∧ Both c z (i+1) N ε)) := by
  obtain ⟨T,D,t,y,h,e,m⟩ := constants u v
  have J := zero_lt_one.trans_le l
  have f := sub_pos.mpr v
  obtain ⟨η,o,F⟩ := for_preimages s k
    (by positivity : 0 < 4*T/((1-r)^2*(τ/L^2)))
    (one_le_mul_of_one_le_of_one_le h l) N a
  refine ⟨η/(T*L),by positivity,?_⟩
  intro n S R d x q B C
  have P := pos_of_mul_pos_left (x.pos.trans_le C) u
  have A := C.trans (mul_le_of_le_one_right P.le v.le)
  obtain ⟨i,g,j⟩ := stop x A
  refine ⟨i,g,j,?_⟩
  rcases lt_or_ge (d*r) ‖critical i c‖ with w|w
  · refine .inl ⟨lt_of_le_of_ne j.le ?_,w,j.position x A⟩
    rintro rfl
    rw [critical_eq] at w
    exact (C.trans_lt w).not_ge (mem_ball_zero_iff.mp (x.wide.2.2.1 x.wide.2.1)).le
  obtain ⟨z,E,U,G⟩ := j.marked s x b l A B u v C w t y h e m
  refine .inr ⟨w,z,E,F (Nat.succ_pos _) ?_ G⟩
  refine U.trans_lt ((mul_le_mul_of_nonneg_left B t.le).trans_lt ?_)
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp q

public theorem Stop.unique_origin (st : Stop c S n i R g) (w : Stop c S n j R f)
    (a : Contraction.First c K τ n S) (l : K ≤ R) : i = j ∧ g 0 = f 0 := by
  have v := (st.order w a l l).mpr (st.position a l)
  have u := (w.order st a l l).mpr (w.position a l)
  refine ⟨le_antisymm u v,?_⟩
  simpa only [Nat.sub_eq_zero_of_le v,iterate_zero_apply] using st.orbit w a l l u

public theorem coverage (s : InfiniteReturns c)
    (p : 0 < τ) (b : τ ≤ 1/8) (l : 1 ≤ L) (u : 0 ≤ r) (v : r < 1)
    (N : ℕ) (a : 0 < ε)
    (h : ∀ δ : ℝ, 0 < δ → ∃ n S R i d g, Contraction.First c R τ n S ∧
      R < δ ∧ d ≤ L*R ∧ R ≤ d*r ∧ Stop c S n i d g ∧ ‖critical i c‖ ≤ d*r ∧
      ∀ z, quad c z = g 0 → ¬Both c z (i+1) N ε) : Ample c := by
  by_contra k
  obtain ⟨δ,t,y⟩ := competition s k p b l u v N a
  obtain ⟨n,S,R,i,d,g,x,q,B,C,j,w,φ⟩ := h δ t
  have D := pos_of_mul_pos_left (x.pos.trans_le C) u
  have A := C.trans (mul_le_of_le_one_right D.le v.le)
  obtain ⟨k,f,m,e⟩ := y x q B C
  obtain ⟨rfl,t⟩ := j.unique_origin m x A
  rcases e with e|⟨_,z,o,j⟩
  · exact w.not_gt e.2.1
  exact φ z (o.trans t.symm) j

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
