module

public import MandelbrotArea.UnivalentReturns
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
# Repulsion in the degree-one case

If a holomorphic map is injective on an open set, its nonescaping
set there, when compact and connected, is a repelling fixed point.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public theorem strict_inverse (t : Continuous f) (o : IsOpenMap f)
    (s : IsOpen U) (i : InjOn f U) (l : AnalyticOnNhd ℂ f U)
    (k : IsCompact (filled f U)) (p : IsPreconnected (filled f U))
    (a : x ∈ filled f U) :
    ∃ n : ℕ, ∃ D K R, StrictImage D K ((invFunOn f U)^[n]) R ∧
      filled f U ⊆ interior K := by
  have z := onto t o s k p
  have h : filled f U ⊆ U := fun _ y ↦ y 0
  obtain ⟨W,w,j,d⟩ := exists_compact_between k (s.inter (o _ s))
    (subset_inter h (z.trans (image_mono h)))
  have u := closure_minimal (interior_subset (s:=W)) w.isClosed
  obtain ⟨n,_,B,b,m,e,g,r⟩ := inward t s i l (w.of_isClosed_subset isClosed_closure u)
    (u.trans (d.trans inter_subset_right)) (u.trans (d.trans inter_subset_left)) j isOpen_interior
  obtain ⟨J,q,y,v⟩ := exists_compact_between k isOpen_interior e
  obtain ⟨R,H⟩ := b.isBounded.subset_ball 0
  have R' := dist_nonneg.trans_lt (mem_ball.mp (H (interior_subset (e a))))
  have A : DifferentiableOn ℂ (invFunOn f U) B := by
    intro z hz
    obtain ⟨y,h,rfl⟩ := m hz
    exact (inverse_analytic s i h (l _ h)).differentiableAt.differentiableWithinAt
  have C := A.iterate g n
  let K := J ∪ (invFunOn f U)^[n] '' B
  refine ⟨n,interior B,K,R,⟨R',interior_subset.trans H,isOpen_interior,
    q.union (b.image_of_continuousOn C.continuousOn),
    union_subset v (image_subset_iff.mpr r),C.mono interior_subset,
    fun _ h ↦ .inr (mem_image_of_mem _ (interior_subset h))⟩,y.trans (interior_mono subset_union_left)⟩

public theorem repelling (t : Continuous f) (o : IsOpenMap f)
    (s : IsOpen U) (i : InjOn f U) (l : AnalyticOnNhd ℂ f U)
    (k : IsCompact (filled f U)) (p : IsPreconnected (filled f U))
    (a : x ∈ filled f U) :
    (filled f U).Subsingleton ∧ f x = x ∧ 1 < ‖deriv f x‖ := by
  obtain ⟨n,D,K,R,h,b⟩ := strict_inverse t o s i l k p a
  let g := invFunOn f U
  have u : SurjOn g (filled f U) (filled f U) :=
    fun z e ↦ ⟨f z,return_step e,i.leftInvOn_invFunOn (e 0)⟩
  have v := contract h k p b (u.iterate n)
  have j := v (return_step a) a
  have y : g x = x := by
    have G : g (f x) = x := i.leftInvOn_invFunOn (a 0)
    rwa [j] at G
  have T := h.attracts (h.sub (interior_subset (b a))) (iterate_fixed y n)
  have H : DifferentiableAt ℂ g (f x) :=
    (inverse_analytic s i (a 0) (l _ (a 0))).differentiableAt
  have E : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [s.mem_nhds (show x ∈ U from a 0)] with z hz
    exact i.leftInvOn_invFunOn hz
  have r := E.deriv_eq
  rw [deriv_comp _ H (l _ (a 0)).differentiableAt,j,deriv_id'] at r
  rw [j] at H
  change ‖deriv (g^[n]) x‖ < 1 at T
  rw [(H.hasDerivAt.iterate x y n).deriv,norm_pow] at T
  have q : ‖deriv g x‖ < 1 := lt_of_not_ge fun w ↦ T.not_ge (one_le_pow₀ w)
  refine ⟨v,j,lt_of_not_ge fun a ↦ ?_⟩
  have L := (mul_le_of_le_one_right (norm_nonneg _) a).trans_lt q
  rw [← norm_mul,r] at L
  exact (lt_irrefl _ (show (1:ℝ) < 1 by simpa only [norm_one] using L))

end
end MandelbrotArea.Periods.Renorm.Envelope
