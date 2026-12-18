module

public import MandelbrotArea.RatRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A single arithmetic update for orbit, derivative and error

The packed update has ten coordinates before encoding. It carries
the parameter and the parameter tolerance unchanged. Decoding the
remaining coordinates gives exactly the existing rational tests.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

open Periods

namespace Machine

public abbrev Vec := Fr × Fr
public abbrev State := Vec × Fr × Vec × Vec × Fr

@[expose] public def point (x : Vec) : Grid.Point := (Fr.value x.1,Fr.value x.2)

@[expose] public def step (a z : Vec) : Vec :=
  (Fr.add (Fr.sub (Fr.mul z.1 z.1) (Fr.mul z.2 z.2)) a.1,
   Fr.add (Fr.add (Fr.mul z.1 z.2) (Fr.mul z.2 z.1)) a.2)

@[expose] public def tangent (z u : Vec) : Vec :=
  (Fr.mul (Fr.nat 2) (Fr.sub (Fr.mul z.1 u.1) (Fr.mul z.2 u.2)),
   Fr.mul (Fr.nat 2) (Fr.add (Fr.mul z.1 u.2) (Fr.mul z.2 u.1)))

@[expose] public def norm2 (z : Vec) : Fr := Fr.add (Fr.mul z.1 z.1) (Fr.mul z.2 z.2)

@[expose] public def error (d : Fr) (z u : Vec) (e : Fr) : Fr :=
  let t := Fr.add (Fr.add (Fr.nat 2) (norm2 z)) (norm2 u)
  Fr.add (Fr.mul (Fr.add t (Fr.mul (Fr.nat 2) e)) e) d

@[expose] public def update (x : State) : State :=
  let a := x.1
  let d := x.2.1
  let z := x.2.2.1
  let u := x.2.2.2.1
  let e := x.2.2.2.2
  (a,d,step a z,tangent z u,error d z u e)

@[expose] public def init (a z : Vec) (r d : Fr) : State :=
  (a,d,z,(Fr.nat 1,Fr.nat 0),r)

@[expose] public noncomputable def regular : Update update := by
  have w := Update.self State
  have a := w.fst
  have d := w.snd.fst
  have z := w.snd.snd.fst
  have u := w.snd.snd.snd.fst
  have e := w.snd.snd.snd.snd
  have C : Update (fun _ : State ↦ Fr.nat 2) := Update.const _
  have r := (((z.fst.fmul z.fst).fsub (z.snd.fmul z.snd)).fadd a.fst).pair
    (((z.fst.fmul z.snd).fadd (z.snd.fmul z.fst)).fadd a.snd)
  have v := (C.fmul ((z.fst.fmul u.fst).fsub (z.snd.fmul u.snd))).pair
    (C.fmul ((z.fst.fmul u.snd).fadd (z.snd.fmul u.fst)))
  have i := (z.fst.fmul z.fst).fadd (z.snd.fmul z.snd)
  have j := (u.fst.fmul u.fst).fadd (u.snd.fmul u.snd)
  have k := ((((C.fadd i).fadd j).fadd (C.fmul e)).fmul e).fadd d
  exact a.pair (d.pair (r.pair (v.pair k)))

@[simp] public lemma step_val (a z : Vec) :
    point (step a z) = Grid.step (point a) (point z) := by
  simp [point,step,Grid.step]

@[simp] public lemma tangent_val (z u : Vec) :
    point (tangent z u) = Grid.tangent (point z) (point u) := by
  simp [point,tangent,Grid.tangent]

@[simp] public lemma norm_val (z : Vec) : Fr.value (norm2 z) = Grid.sq (point z) := by
  simp [point,norm2,Grid.sq]

public theorem execution (a z : Vec) (r d : Fr) (q : ℕ) :
    let x := update^[q] (init a z r d)
    x.1 = a ∧ x.2.1 = d ∧
    (point x.2.2.1,point x.2.2.2.1) = Grid.track (point a) (point z) q ∧
    Fr.value x.2.2.2.2 = Grid.bound (point a) (point z) (Fr.value r) (Fr.value d) q := by
  induction q with
  | zero => simp [init,Grid.track,Grid.bound,point]
  | succ q ih =>
    obtain ⟨A,D,T,E⟩ := ih
    rw [iterate_succ_apply',Grid.track,Grid.bound,← T,← E]
    simp [update,error,A,D]

end Machine

@[expose] public def Points (L : ℕ → ℕ) (x : Rows Grid.Point) :=
  Numeric L (fun n i ↦ (x n i).1) × Numeric L (fun n i ↦ (x n i).2)

namespace Points

open Machine
variable {L : ℕ → ℕ} {x z : Rows Grid.Point} {r d : Rows ℚ} {q : Rows ℕ}

public structure Realization (L : ℕ → ℕ) (x : Rows Grid.Point) where
  v : Rows Vec
  table : Data L v
  value : ∀ n i, point (v n i) = x n i

@[expose] public noncomputable def realise (a : Points L x) : Realization L x := by
  obtain ⟨u,b,f⟩ := a.1
  obtain ⟨v,k,g⟩ := a.2
  exact ⟨_,b.pair k,fun n i ↦ Prod.ext (f n i) (g n i)⟩

@[expose] public noncomputable def values {v : Rows Vec} (a : Data L v) (e : ∀ n i, point (v n i) = x n i) :
    Points L x :=
  ⟨⟨_,a.fst,fun n i ↦ congrArg Prod.fst (e n i)⟩,⟨_,a.snd,fun n i ↦ congrArg Prod.snd (e n i)⟩⟩

@[expose] public noncomputable def norm (a : Points L x) : Numeric L (fun n i ↦ Grid.sq (x n i)) :=
  (a.1.mul a.1).add (a.2.mul a.2)

@[expose] public noncomputable def difference (a : Points L x) (b : Points L z) :
    Points L (fun n i ↦ Grid.delta (x n i) (z n i)) :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩

@[expose] public noncomputable def run (a : Points L x) (b : Points L z) (u : Numeric L r)
    (v : Numeric L d) (w : Pack L q) :
    Points L (fun n i ↦ (Grid.track (x n i) (z n i) (q n i)).1) ×
    Points L (fun n i ↦ (Grid.track (x n i) (z n i) (q n i)).2) ×
    Numeric L (fun n i ↦ Grid.bound (x n i) (z n i) (r n i) (d n i) (q n i)) := by
  obtain ⟨A,eA,kA⟩ := a.realise
  obtain ⟨Z,eZ,kZ⟩ := b.realise
  obtain ⟨R,eR,kR⟩ := u
  obtain ⟨D,eD,kD⟩ := v
  have m : Data L (fun n i ↦ init (A n i) (Z n i) (R n i) (D n i)) :=
    eA.pair (eD.pair (eZ.pair ((Data.const w.len (Fr.nat 1,Fr.nat 0)).pair eR)))
  have t := regular.run m w
  have h (n i) := execution (A n i) (Z n i) (R n i) (D n i) (q n i)
  refine ⟨values t.snd.snd.fst ?_,values t.snd.snd.snd.fst ?_,⟨_,t.snd.snd.snd.snd,?_⟩⟩
  · intro n i
    rw [← kA,← kZ,← (h n i).2.2.1]
  · intro n i
    rw [← kA,← kZ,← (h n i).2.2.1]
  · intro n i
    rw [← kA,← kZ,← kR,← kD]
    exact (h _ _).2.2.2

@[expose] public noncomputable def initial (a : Points L x) (w : Pack L q) :
    Points L (fun n i ↦ Grid.initial (x n i) (q n i)) := by
  have e (b : Grid.Point) (k : ℕ) : Grid.initial b k = (Grid.track b b k).1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Grid.initial,Grid.track,ih]
  simp_rw [e]
  exact (a.run a (Numeric.const w.len 0) (Numeric.const w.len 0) w).1

end Points

end MandelbrotArea.ArithmeticTerm
