module

public import MandelbrotArea.SolidRoots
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Connected intersections across arbitrary renormalization levels

The maximum principle and the finite-zero lifting theorem apply to
both the primitive and satellite cases, including intersections of
two connected unions of several levels.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

open Julia

public theorem inter (A : IsCompact U) (a : IsPreconnected U)
    (B : IsCompact V) (b : IsPreconnected V) (h : solid (U ∪ V) ⊆ U ∪ V) :
    IsPreconnected (U ∩ V) := by
  apply isPreconnected_closed_iff.mpr
  rintro P Q p q l ⟨x,m,i⟩ ⟨y,n,j⟩
  by_contra z
  have D : Disjoint (U ∩ V ∩ P) (U ∩ V ∩ Q) :=
    disjoint_left.mpr fun w t s ↦ z ⟨w,t.1,t.2,s.2⟩
  have H := A.inter_right B.isClosed
  obtain ⟨G,C,L,R,T,_⟩ := cones (H.inter_right p) (H.isClosed.inter q) D empty_thin
  have t : Disjoint U (V ∩ {z | G z = 0}) := by
    apply disjoint_left.mpr
    rintro w f ⟨g,d⟩
    exact (l ⟨f,g⟩).elim (fun s ↦ (L w ⟨⟨f,g⟩,s⟩).ne' d)
      (fun s ↦ (R w ⟨⟨f,g⟩,s⟩).ne d)
  obtain ⟨F,E,Y,Z,_,r⟩ := cones A (B.isClosed.inter
    (isClosed_eq C continuous_const)) t T
  let W (z : ℂ) : ℂ := ⟨F z,G z⟩
  have k : Continuous W := by
    simp only [W,Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp E).add
      ((Complex.continuous_ofReal.comp C).mul continuous_const)
  have g : {z | W z = 0}.Finite :=
    r.subset fun _ u ↦ ⟨congrArg Complex.re u,congrArg Complex.im u⟩
  have o (z) (v : z ∈ V) : F z < 0 ∨ G z ≠ 0 :=
    or_iff_not_imp_right.mpr fun s ↦ Z z ⟨v,not_not.mp s⟩
  have w (z) (u : z ∈ U ∪ V) (e : W z = 0) : False := by
    have f : F z = 0 := congrArg Complex.re e
    have t : G z = 0 := congrArg Complex.im e
    exact u.elim (fun m ↦ (Y _ m).ne' f) fun m ↦
      (o _ m).elim (fun v ↦ v.ne f) (fun v ↦ v t)
  obtain ⟨f,d,J⟩ := root (A.union B) h k g w
  have y' := square_sign a b d (fun z v ↦ by rw [J z (.inl v)]; exact Y z v)
    (fun z v ↦ by rw [J z (.inr v)]; exact o z v) m n
  rw [J x (.inl m.1),J y (.inl n.1)] at y'
  exact y'.not_ge (mul_nonpos_of_nonneg_of_nonpos (L _ ⟨m,i⟩).le (R _ ⟨n,j⟩).le)

public theorem Family.inter (s : Family (Julia.body c) A) (k : IsPreconnected A)
    (t : Family (Julia.body c) B) (l : IsPreconnected B) : IsPreconnected (A ∩ B) :=
  Envelope.inter s.finite k t.finite l ((s.union t).full (body_full c))

public theorem levels {P Q : Set ℂ} (s : Level c q U V) (t : Level c n P Q)
    (m : i ≤ q) (l : j ≤ n) :
    IsPreconnected (tile c q U i ∩ tile c n P j) :=
  (tile_family s m).inter (tile_conn s i).2 (tile_family t l) (tile_conn t j).2

end
end MandelbrotArea.Periods.Renorm.Envelope
