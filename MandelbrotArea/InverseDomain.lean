module

public import MandelbrotArea.SquaringChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A quadratic-like map from an inverse in the squared coordinate

The inverse is defined on a round disk and its image must stay
inside a strictly smaller squared radius. Compactness of each
preimage follows by taking the full square-root preimage of a
compact set. No boundary extension of either chart is required.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public lemma square_compact {K : Set ℂ} (k : IsCompact K) : IsCompact (squarePre K) := by
  have c : IsClosed (squarePre K) := k.isClosed.preimage (by fun_prop)
  obtain ⟨R,b⟩ := (isBounded_iff_subset_closedBall (0:ℂ)).mp k.isBounded
  refine (isCompact_closedBall (0:ℂ) (R+1)).of_isClosed_subset c ?_
  intro x hx
  have v : ‖x^2‖ ≤ R := mem_closedBall_zero_iff.mp (b hx)
  rw [norm_pow] at v
  exact mem_closedBall_zero_iff.mpr (by nlinarith)

public theorem inverse_domain {f g : ℂ → ℂ} {r R : ℝ} (p : 0 < R) (l : r < R^2)
    (a : AnalyticOnNhd ℂ f univ) (b : AnalyticOnNhd ℂ g (ball 0 R))
    (i : InjOn g (ball 0 R)) (c : ‖f 0‖ < R) (z : g (f 0) = 0)
    (m : ∀ y ∈ ball (0:ℂ) R, ‖g y‖ ≤ r)
    (e : ∀ y ∈ ball (0:ℂ) R, ∀ x : ℂ, x^2 = g y → f x = y) :
    QuadraticLike f (squarePre (g '' ball 0 R)) (ball 0 R) := by
  let U := squarePre (g '' ball 0 R)
  obtain ⟨ψ,h,k⟩ := round_chart p c
  have d : AnalyticOnNhd ℂ (g ∘ ψ) disk :=
    fun w hw ↦ (b _ (h.bij.mapsTo hw)).comp (h.analytic _ hw)
  have j := i.comp h.bij.injOn h.bij.mapsTo
  obtain ⟨φ,u,v,t⟩ := square_chart d j (by rw [comp_apply,k,z])
  rw [image_comp,h.bij.image_eq] at u
  have op : IsOpen U := by
    rw [show U = φ '' disk from u.bij.image_eq.symm]
    exact u.openImage _ isOpen_ball Subset.rfl
  have bound : closure U ⊆ squarePre (closedBall 0 r) := by
    refine closure_minimal ?_ (isClosed_closedBall.preimage (by fun_prop))
    rintro x ⟨y,hy,q⟩
    change g y = x^2 at q
    change x^2 ∈ closedBall (0:ℂ) r
    rw [← q]
    exact mem_closedBall_zero_iff.mpr (m y hy)
  refine ⟨op,isOpen_ball,(square_compact (isCompact_closedBall _ _)).of_isClosed_subset
    isClosed_closure bound,?_,a.mono (subset_univ _),?_,?_,φ,ψ,u,h,v,?_⟩
  · intro x hx
    have w : ‖x^2‖ ≤ r := mem_closedBall_zero_iff.mp (bound hx)
    rw [norm_pow] at w
    exact mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ 2 p.le (w.trans_lt l))
  · rintro x ⟨y,hy,q⟩
    rwa [e y hy x q.symm]
  · intro K s cp
    have inv : U ∩ f ⁻¹' K = squarePre (g '' K) := by
      ext x
      constructor
      · rintro ⟨⟨y,hy,w⟩,gk⟩
        exact ⟨y,(e y hy x w.symm) ▸ (show f x ∈ K from gk),w⟩
      · rintro ⟨y,hy,w⟩
        exact ⟨⟨y,s hy,w⟩,show f x ∈ K from (e y (s hy) x w.symm).symm ▸ hy⟩
    rw [inv]
    exact square_compact (cp.image_of_continuousOn (b.continuousOn.mono s))
  · intro w hw
    exact e _ (h.bij.mapsTo (disk_square hw)) _ (t w hw)

end
end MandelbrotArea.Periods.Renorm
