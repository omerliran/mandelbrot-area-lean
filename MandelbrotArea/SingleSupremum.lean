module

public import MandelbrotArea.SingleProgram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sharp upper bound using one sine layer, independent of the starting point
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

open PureZeta Explicit ArithmeticTerm LatticeTheta
variable {f : ℕ → ℕ} {S : ℝ}


@[expose] public def path (p : MapsRows f) (t : ℝ) := line (program p) (t^2)

public theorem syntax_path (p : MapsRows f) : Expr 1 (path p) :=
  single_layer (program p)

public theorem entire_path (p : MapsRows f) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ t : ℝ, G t = (path p t:ℂ) :=
  (syntax_path p).entire

public lemma bound (h : Below f S) (p : MapsRows f) (t : ℝ) : path p t ≤ S := by
  obtain ⟨s,z,w⟩ := upper (program p) (sq_nonneg t)
  exact w.trans (major h p s z)

public lemma realizes (h : Below f S) (d : S < 128) (p : MapsRows f) (n : ℕ) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      Tendsto (fun i ↦ path p (T i)) atTop (𝓝 (mass f n)) := by
  obtain ⟨m,z,k,v⟩ := witness h d p n
  obtain ⟨T,a,t,u⟩ := approaches (program p) k z
  rw [v] at u
  refine ⟨fun i ↦ Real.sqrt (T i),Real.tendsto_sqrt_atTop.comp t,?_⟩
  exact u.congr (fun i ↦ by
    exact congrArg (line (program p)) (Real.sq_sqrt (a i).le).symm)

public theorem lub (h : Below f S) (d : S < 128) (p : MapsRows f) (A : ℝ) :
    IsLUB (path p '' Ici A) S := by
  constructor
  · rintro _ ⟨t,_,rfl⟩
    exact bound h p t
  intro b u
  apply le_of_tendsto h.limit
  apply Eventually.of_forall
  intro n
  obtain ⟨T,t,v⟩ := realizes h d p n
  apply le_of_tendsto v
  filter_upwards [t.eventually (eventually_ge_atTop A)] with i z
  exact u ⟨T i,z,rfl⟩

public theorem sup_eq (h : Below f S) (d : S < 128) (p : MapsRows f) :
    (⨆ t, path p t) = S := by
  have v : IsLUB (range (path p)) S := by
    constructor
    · rintro _ ⟨t,rfl⟩
      exact bound h p t
    intro b l
    exact (lub h d p 0).2 (fun _ k ↦ l (image_subset_range _ _ k))
  exact v.csSup_eq (range_nonempty _)

end Single

end
end MandelbrotArea.Sharp
