module

public import MandelbrotArea.SharpTop
public import MandelbrotArea.SharpDense
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the bound from a single real variable on any right half-line
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open PureZeta Explicit ArithmeticTerm LatticeTheta
variable {f : ℕ → ℕ} {S : ℝ}

variable {α : Type}

public lemma loss_tendsto (l : List (Gate α)) {x : ℕ → α → ℝ} {y : α → ℝ}
    (u : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n ↦ loss (x n) l) atTop (𝓝 (loss y l)) := by
  have a (i : Atom α) : Tendsto (fun n ↦ get (x n) i) atTop (𝓝 (get y i)) := by
    cases i with
    | inl i => exact tendsto_pi_nhds.mp u i
    | inr _ => exact tendsto_const_nhds
  have b (i : Atom α) :
      Tendsto (fun n ↦ ripple (get (x n) i)) atTop (𝓝 (ripple (get y i))) :=
    Real.continuous_sin.continuousAt.tendsto.comp (tendsto_const_nhds.mul (a i))
  induction l with
  | nil => simp [loss]
  | cons g l ih =>
    simp only [loss,List.map_cons,List.sum_cons]
    apply Tendsto.add _ ih
    unfold fee fault
    exact tendsto_const_nhds.mul <|
      (((((((a g.a).add (a g.b)).sub ((a g.c).mul (a g.d))).pow 2).add
        ((b g.a).pow 2)).add ((b g.b).pow 2)).add
        (((a g.c).pow 2).mul ((b g.d).pow 2))).add
        (((a g.d).pow 2).mul ((b g.c).pow 2)) |>.add (((b g.c).pow 2).mul ((b g.d).pow 2))

public lemma objective_tendsto (p : MapsRows f)
    {x : ℕ → Registers p → ℝ} {y : Registers p → ℝ} {s : ℕ → ℝ} {a : ℝ}
    (u : Tendsto x atTop (𝓝 y)) (v : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun n ↦ objective p (x n) (s n)) atTop (𝓝 (objective p y a)) := by
  have c : Continuous (fun z : ℝ × ℝ × ℝ ↦ goal z.1 z.2.1 z.2.2) := by
    unfold goal reward ripple flat;fun_prop
  exact tendsto_const_nhds.mul ((c.continuousAt.tendsto.comp
    ((tendsto_pi_nhds.mp u (pin p 1)).prodMk_nhds
      ((tendsto_pi_nhds.mp u (pin p 2)).prodMk_nhds v))).sub (loss_tendsto _ u))

@[expose] public def path (p : MapsRows f) (t : ℝ) := objective p
  (fun i ↦ wave (Encodable.encode (some i)) t ^ 2)
  (wave (Encodable.encode (none : Option (Registers p))) t)

public theorem path_approaches (p : MapsRows f) (x : Registers p → ℝ)
    (u : ∀ i, 0 ≤ x i) (s : ℝ) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n ↦ path p (t n)) atTop (𝓝 (objective p x s)) := by
  let y : Option (Registers p) → ℝ := fun i ↦ i.elim s (fun j ↦ Real.sqrt (x j))
  obtain ⟨t,a,h⟩ := dense_code y
  refine ⟨t,a,objective_tendsto p (tendsto_pi_nhds.mpr fun i ↦ ?_) (tendsto_pi_nhds.mp h none)⟩
  have k := (tendsto_pi_nhds.mp h (some i)).pow 2
  have e : y (some i)^2 = x i := Real.sq_sqrt (u i)
  rw [e] at k
  exact k

public theorem path_lub (h : Below f S) (d : S < 128) (p : MapsRows f) (A : ℝ) :
    IsLUB (path p '' Ici A) S := by
  constructor
  · rintro _ ⟨t,_,rfl⟩
    exact bound h p _ (fun i ↦ sq_nonneg _) _
  intro b l
  apply (sharp h d p).2
  rintro _ ⟨x,s,u,rfl⟩
  obtain ⟨t,a,v⟩ := path_approaches p x u s
  apply le_of_tendsto v
  filter_upwards [a.eventually (eventually_ge_atTop A)] with n z
  exact l ⟨t n,z,rfl⟩

end
end MandelbrotArea.Sharp
