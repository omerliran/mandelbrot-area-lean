module

public import MandelbrotArea.RimReturnProlong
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
# A connected band of preceding critical values at every small scale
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

public theorem Missing.cross_band (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (l : ε ≤ 1) (t : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n}, 0 < R → R < δ →
      R ≤ ‖critical n c‖ → ‖critical n c‖ ≤ 4*R →
      (∀ k ≤ n, size c k ≤ 4*R → ‖dyn c (n+1)‖ ≤ K*‖dyn c k‖) →
      Shape.Crosses c n R ε K := by
  obtain ⟨δ,b,h⟩ := a.connected_drop s e l (zero_lt_one.trans_le t)
  refine ⟨δ,b,?_⟩
  intro R n p q z d f
  have V : Shape.hull c R ε ∅ = closedBall 0 (4*R) := by simp [Shape.hull]
  apply Shape.prolong (h p q) p e l t f (m:=n) (I:=∅) le_rfl le_rfl
    (by simp [Shape.Band]) _ _ _ z (by simp)
  · rw [V]
    exact (convex_closedBall _ _).isPreconnected
  · rw [V]
    exact closedBall_subset_closedBall (by linarith only [p])
  rw [V]
  exact mem_closedBall_zero_iff.mpr d

public lemma Missing.minimum (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < R) (b : 0 < B) :
    ∃ n, ‖critical n c‖ ≤ 4*R ∧ ‖dyn c (n+1)‖ < B ∧
      ∀ k ≤ n, size c k ≤ 4*R → ‖dyn c (n+1)‖ ≤ ‖dyn c k‖ := by
  let A := min B 1
  obtain ⟨i,y,w,_⟩ := a.first_small s p (lt_min b one_pos)
  have m : ∃ i, ‖critical i c‖ ≤ 4*R ∧ ‖dyn c (i+1)‖ < A :=
    ⟨i,by linarith only [y,p],w⟩
  obtain ⟨x,z⟩ := Nat.find_spec m
  refine ⟨_,x,z.trans_le (min_le_left _ _),?_⟩
  rintro (_|k) l v
  · change _ ≤ ‖(1:ℂ)‖
    simpa using (z.le.trans (min_le_right B 1))
  rw [size,zero_start] at v
  exact z.le.trans (le_of_not_gt (fun i ↦ Nat.find_min m l ⟨v,i⟩))

public lemma Missing.edge (a : Missing c) (s : InfiniteReturns c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n}, 0 < R → R < δ →
      (∀ k ≤ n, size c k ≤ 4*R → ‖dyn c (n+1)‖ ≤ ‖dyn c k‖) →
      R ≤ ‖critical n c‖ := by
  obtain ⟨δ,b,h⟩ := a.ratio s one_lt_two (by norm_num : (0:ℝ) < 2)
  refine ⟨δ,b,?_⟩
  intro R n p q f
  by_contra! t
  have Z : size c (n+1) < R := by rw [size,zero_start];exact t
  let Q := fun k ↦ size c k ≤ 2 * size c (n+1)
  let k := Nat.findGreatest Q n
  have y : k ≤ n := Nat.findGreatest_le _
  have b₀ : size c k ≤ 2 * size c (n+1) :=
    Nat.findGreatest_spec (Nat.zero_le n) (show Q 0 by simp [Q,size])
  have F := h (Nat.lt_succ_of_le y) (Z.trans q) b₀ (fun j l m ↦
    le_of_not_ge (Nat.findGreatest_is_greatest (P:=Q) l (Nat.le_of_lt_succ m)))
  have T := (div_le_iff₀ (norm_pos_iff.mpr (s.nonzero k))).mpr
    (show ‖dyn c (n+1)‖ ≤ 1*‖dyn c k‖ from by
      rw [one_mul];exact f k y (by linarith only [b₀,Z,p]))
  linarith only [F,T]

public theorem Missing.bands (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (l : ε ≤ 1) (t : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R B}, 0 < R → R < δ → 0 < B →
      ∃ n, R ≤ ‖critical n c‖ ∧ ‖critical n c‖ ≤ 4*R ∧
        ‖dyn c (n+1)‖ < B ∧ Shape.Crosses c n R ε K := by
  obtain ⟨δ,b,h⟩ := a.cross_band s e l t
  obtain ⟨η,d,w⟩ := a.edge s
  refine ⟨min δ η,lt_min b d,?_⟩
  intro R B p q f
  obtain ⟨n,m,z,u⟩ := a.minimum s p f
  have M := w p (lt_min_iff.mp q).2 u
  exact ⟨_,M,m,z,h p (lt_min_iff.mp q).1 M m (fun i j g ↦
    (u i j g).trans (le_mul_of_one_le_left (norm_nonneg _) t))⟩

/-- It suffices to find small scales with an obstruction to the
connected band of critical values. The threshold B can depend on R. -/
public theorem coverage_of_band_gap (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (e : 0 < ε) (l : ε ≤ 1) (t : 1 ≤ K)
    (g : ∀ δ : ℝ, 0 < δ → ∃ R B, 0 < R ∧ R < δ ∧ 0 < B ∧
      ∀ n, R ≤ ‖critical n c‖ → ‖critical n c‖ ≤ 4*R →
        ‖dyn c (n+1)‖ < B → ¬Shape.Crosses c n R ε K) :
    Ample c := by
  by_contra y
  have a := (failure_cases s y).resolve_left h
  obtain ⟨δ,b,w⟩ := a.bands s e l t
  obtain ⟨R,B,p,q,u,v⟩ := g δ b
  obtain ⟨n,m,j,d,x⟩ := w p q u
  exact v n m j d x

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
