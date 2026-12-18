module

public import MandelbrotArea.QuarticBox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unique zero-energy extension

The base registers are unchanged. Successful assignments are in bijection
with successful assignments of the original system.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

variable {X Y : Fin D → ℕ} {l : List (Gate (Option (Fin D)))} {t : Template}

variable {z' : Fin (size D) → ℕ} {f : ℕ → ℕ} {d : ℕ → ℕ → ℕ}

@[expose] public def left (z : Fin (size D) → ℕ) := z ∘ first (m:=D) (n:=D+2)
@[expose] public def right (z : Fin (size D) → ℕ) :=
  (z ∘ last (m:=D) (n:=D+2)) ∘ first (m:=D) (n:=2)
@[expose] public def endPair (z : Fin (size D) → ℕ) :=
  (z ∘ last (m:=D) (n:=D+2)) ∘ last (m:=D) (n:=2)
@[expose] public def V (z : Fin (size D) → ℕ) := endPair z 0
@[expose] public def U (z : Fin (size D) → ℕ) := endPair z 1

@[expose] public def residual (s : ℕ) (l : List (Gate (Option (Fin D))))
    (z : Fin (size D) → ℕ) :=
  total (V z) (U z) s (left z) (right z) l

@[expose] public def lift (X : Fin D → ℕ) : Fin (size D) → ℕ :=
  let v := B X * B X
  join X (join (fun i ↦ v*X i) ![v,v*v])

@[simp] public lemma left_lift (X : Fin D → ℕ) : left (lift X) = X := join_first _ _

public lemma lift_ok (g : valid (put s X) l) : residual s l (lift X) = 0 := by
  unfold residual
  rw [left_lift]
  unfold V U endPair right lift size
  dsimp only
  rw [join_last,join_last,join_first]
  exact certified rfl rfl (fun _ ↦ rfl) g

public theorem lift_iff :
    residual s l z' = 0 ↔ valid (put s (left z')) l ∧ lift (left z') = z' := by
  constructor
  · intro h
    obtain ⟨a,b,c,e⟩ := zero_iff.mp (show total (V z') (U z') s (left z') (right z') l = 0
      from h)
    refine ⟨e,joined (left_lift _) ?_⟩
    unfold lift
    dsimp only
    rw [join_last,← a]
    apply joined
    · rw [join_first]
      exact (funext c).symm
    rw [join_last,← b]
    funext i
    fin_cases i <;> rfl
  · rintro ⟨h,f⟩
    exact (congrArg (residual s l) f).symm.trans (lift_ok h)

public lemma all_slots {G : ℕ → Prop} (z : Fin (size D) → ℕ)
    (x : ∀ i, G (left z i)) (y : ∀ i, G (right z i))
    (v : G (V z)) (u : G (U z)) : ∀ i, G (z i) := by
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=D) (n:=D+2)).surjective i
  rcases j with k|j
  · exact x k
  obtain ⟨k,rfl⟩ := (finSumFinEquiv (m:=D) (n:=2)).surjective j
  rcases k with a|a
  · exact y a
  fin_cases a
  · exact v
  exact u

public theorem bounded (h : residual s l z' ≠ 0) (u : weight D * residual s l z' ≤ n) :
    ∀ i, z' i < radix D n := by
  have b := (fits (Nat.pos_of_ne_zero h) u).2
  obtain ⟨v,k,t⟩ := small_box (v:=V z') (u:=U z') (s:=s) (X:=left z') (Y:=right z') (l:=l) rfl h
  exact all_slots (G:=fun x ↦ x < radix D n) z'
    (fun i ↦ (t i).1.trans_le b) (fun i ↦ (t i).2.trans_le b) (v.trans_le b) (k.trans_le b)

end
end MandelbrotArea.LatticeTheta.Quartic
