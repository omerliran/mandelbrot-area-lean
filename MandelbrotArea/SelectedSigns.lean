module

public import MandelbrotArea.MarkedPartition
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
# Extracting points in distinct complementary regions

A signed curve returning to the opposite sheet forces one point per
bridge. All points are selected from the finite cuts. Two selected
points cannot be joined by a continuum missing every bridge.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {T : ι → Set ℝ} {W : Set ℝ} {t u : ℝ}
variable {X : ι → Set ℂ} {F : ℝ → ℂ × ℂ}

public theorem Split.follow (s : Split T t u W) (h : Bridges X p b)
    (v : ∀ i, Disjoint V (X i)) (f : Continuous F)
    (q : ∀ x, (F x).2^2 = factor b (F x).1 p)
    (d : ∀ i x, (F x).1 ∈ X i → x ∈ T i)
    (e : ∀ x ∈ W, (F x).1 ∈ V) :
    ∀ a z : Node V p b, a.val = F t → z.val = F u → (h.label v).joins a z := by
  induction s with
  | @one L x y i c m n o =>
    rintro a z j l
    apply (h.label v).single
    refine ⟨i,fun k t ↦ ?_⟩
    change Signed (X k) p b a.val z.val
    rw [j,l]
    exact signed_arc c f.continuousOn (h.compact k) (h.far k) (h.near k)
      (fun w s r ↦ o _ t _ s (d k _ r)) (fun _ _ ↦ q _) m n
  | @join x y z B D a _ _ i j =>
    let w : Node V p b := ⟨F y,e _ (.inl a.ends.2.1),q y⟩
    intro u v' l t
    exact (h.label v).concat (i (fun _ r ↦ e _ (.inl r)) u w l rfl)
      (j (fun _ r ↦ e _ (.inr r)) w v' rfl t)

namespace Bridges
variable [Fintype ι] [Nonempty ι] (h : Bridges X p b)

public lemma obstruction (h : Bridges X p b) (l : ∀ i, Disjoint V (X i))
    (u v : Node V p b) (a : (h.label l).apart u v) (j : IsPreconnected D)
    (g : ∀ i, Disjoint D (X i)) (s : u.val.1 ∈ D) (k : v.val.1 ∈ D) : False := by
  let i := Classical.arbitrary ι
  have f : IsCompact (⋃ i, X i) := isCompact_iUnion h.compact
  have m : b ∈ ⋃ i, X i := mem_iUnion.mpr ⟨i,h.far i⟩
  have c : Disjoint D (⋃ i, X i) := disjoint_iUnion_right.mpr g
  obtain ⟨r,t⟩ := move f m j c s k
  have y : (r p * u.val.2)^2 = v.val.2^2 := by
    rw [mul_pow,u.property.2,v.property.2,t.eqn _ (mem_iUnion.mpr ⟨i,h.near i⟩)]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ y with e|e
  · exact a.1 fun i ↦ ⟨r,t.restrict (subset_iUnion X i),e⟩
  exact a.2.2.1 fun i ↦ ⟨r,t.restrict (subset_iUnion X i),e⟩

include h in
public theorem choose (s : Split T t u W) (v : ∀ x ∈ W, Gap T x)
    (f : Continuous F) (q : ∀ x, (F x).2^2 = factor b (F x).1 p)
    (d : ∀ i x, (F x).1 ∈ X i → x ∈ T i) (k : F u = change (F t)) :
    ∃ g : ι → ℝ, (∀ i, g i ∈ W) ∧ ∀ i j, i ≠ j → ∀ D, IsPreconnected D →
      (∀ l, Disjoint D (X l)) → (F (g i)).1 ∈ D → (F (g j)).1 ∉ D := by
  classical
  let V := (fun x ↦ (F x).1) '' W
  have a : ∀ i, Disjoint V (X i) := by
    intro i
    apply disjoint_left.mpr
    rintro _ ⟨x,w,rfl⟩ e
    exact v _ w i (d _ _ e)
  let z : Node V p b := ⟨F t,mem_image_of_mem _ s.ends.1,q t⟩
  have c := s.follow h a f q d (fun _ e ↦ mem_image_of_mem _ e) z (reverse z) rfl k.symm
  obtain ⟨r,l⟩ := (h.label a).distinct double ⟨z,c⟩
  choose g y w using fun i ↦ (show (r i).val.1 ∈ (fun x ↦ (F x).1) '' W from (r i).property.1)
  refine ⟨g,y,fun i j e D o b' ↦ ?_⟩
  change ∀ i, (F (g i)).1 = (r i).val.1 at w
  rw [w i,w j]
  exact fun m n ↦ h.obstruction a _ _ (l i j e) o b' m n

end Bridges

end
end MandelbrotArea.Periods.Renorm.Separation
