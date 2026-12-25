module

public import MandelbrotArea.CaptureReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Ray.Analytic.Log
import Ray.Koebe.Koebe

/-!
# Almost every dynamical Julia point enters the little filled set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Capture
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z w : ℂ} {q n i m k : ℕ} {r R δ : ℝ}
  {U V A X : Set ℂ} {f g : ℂ → ℂ}

public lemma edge_image (h : c ∈ M) (a : x ∈ frontier (body c)) (n : ℕ) :
    (quad c)^[n] x ∈ frontier (body c) := by
  have t : Tip.bounded c x := (body_compact h).isClosed.frontier_subset a
  refine ⟨subset_closure (t.advance n),fun b ↦ a.2 ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have v := (entire c n).continuous.continuousAt (x:=x)
  refine mem_of_superset (v (mem_interior_iff_mem_nhds.mp b)) ?_
  intro z m
  have l := (body_iff h).mp (show point c z n ∈ body c from m)
  rw [value_iter] at l
  exact (body_iff h).mpr ((value_le c z).eq_or_lt.resolve_right fun r ↦
    (pow_lt_one₀ (value_pos c z).le r (show (2:ℕ)^n ≠ 0 by positivity)).ne l)

public lemma gap (a : x ∈ frontier (body c)) (p : 0 < r) :
    ∃ y ∈ ball x r, y ∉ body c := by
  by_contra! t
  exact a.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds x p) (fun _ e ↦ t _ e)))

/-- A uniform escaping disk in local coordinates at the prescribed
scale, valid at all points of this Julia set. -/
public lemma holes (h : c ∈ M) (p : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ x ∈ frontier (body c),
       ∃ z : ℂ, ‖z‖ < 1/2 ∧ ∀ w ∈ ball z r, x+(R:ℂ)*w ∉ body c := by
  have k := (body_compact h).of_isClosed_subset isClosed_frontier
    (body_compact h).isClosed.frontier_subset
  apply k.induction_on (p:=fun S ↦ ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ x ∈ S,
       ∃ z : ℂ, ‖z‖ < 1/2 ∧ ∀ w ∈ ball z r, x+(R:ℂ)*w ∉ body c)
  · exact ⟨1/2,by norm_num,le_rfl,fun _ a ↦ a.elim⟩
  · rintro _ _ u ⟨r,b,t,f⟩
    exact ⟨r,b,t,fun _ a ↦ f _ (u a)⟩
  · rintro _ _ ⟨r,P,A,F⟩ ⟨s,Q,B,G⟩
    refine ⟨min r s,lt_min P Q,(min_le_left _ _).trans A,fun x m ↦ ?_⟩
    rcases m with u|v
    · obtain ⟨z,t,b⟩ := F _ u
      exact ⟨z,t,fun _ l ↦ b _ (ball_subset_ball (min_le_left _ _) l)⟩
    obtain ⟨z,t,b⟩ := G _ v
    exact ⟨z,t,fun _ l ↦ b _ (ball_subset_ball (min_le_right _ _) l)⟩
  intro x a
  obtain ⟨y,e,b⟩ := gap a (half_pos p)
  let z := (y-x)/(R:ℂ)
  have l : ‖z‖ < 1/2 := by
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_iff₀ p,← dist_eq_norm]
    linarith [mem_ball.mp e]
  have j : x+(R:ℂ)*z ∉ body c := by
    unfold z
    rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]
  have C : Continuous (fun t : ℂ × ℂ ↦ t.1+(R:ℂ)*t.2) :=
    continuous_fst.add (continuous_const.mul continuous_snd)
  have W := (body_compact h).isClosed.isOpen_compl.preimage C
  obtain ⟨U,u,V,v,M⟩ := mem_nhds_prod_iff.mp (W.mem_nhds
    (x:=(x,z)) (mem_compl j))
  obtain ⟨r,P,L⟩ := Metric.mem_nhds_iff.mp v
  exact ⟨U,mem_nhdsWithin_of_mem_nhds u,min r (1/2),lt_min P (by norm_num),
    min_le_right _ _,fun x d ↦ ⟨z,l,fun w m ↦ M
      (show (x,w) ∈ U ×ˢ V from ⟨d,L (ball_subset_ball (min_le_left _ _) m)⟩)⟩⟩

/-- On sufficiently late inverse disks at a Julia point, the
derivative at their center is uniformly small. -/
public lemma late (h : c ∈ M) (a : x ∈ frontier (body c)) (p : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (R : ℝ) (g : ℂ → ℂ), R ≤ 1 →
      Pullback c ((quad c)^[n] x) n R g → g 0 = x → ‖deriv g 0‖ ≤ δ := by
  obtain ⟨y,d,b⟩ := gap a (show 0 < δ/4 by positivity)
  have t : ∃ k : ℕ, 3 < ‖(quad c)^[k] y‖ := by
    by_contra! m
    exact b (Tip.bounded_of h m)
  obtain ⟨k,e⟩ := t
  refine ⟨k,fun n u R g A L f ↦ le_of_not_gt fun v ↦ ?_⟩
  obtain ⟨w,m,rfl⟩ := koebe_quarter L.ana L.inj (show y ∈ _ from by
    rw [f]
    exact ball_subset_ball (by linarith : δ/4 ≤ ‖deriv g 0‖/4) d)
  apply e.not_ge
  apply source_bound (n:=n-k) h
  rw [← iterate_add_apply,Nat.sub_add_cancel u,L.solves _ m]
  have T : Tip.bounded c x := (body_compact h).isClosed.frontier_subset a
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg L.pos.le]
  linarith [show ‖(quad c)^[n] x‖ ≤ 2 from T n,
    mul_le_of_le_one_right L.pos.le (mem_ball_zero_iff.mp m).le]

/-- A hole inside the target gives a hole in the pullback, on the
scale of the derivative at zero. -/
public lemma pulled_hole (l : Pullback c y n R g) (d : g 0 = x)
    (p : 0 < r) (u : r ≤ 1/2) (a : ‖z‖ < 1/2)
    (b : ∀ w ∈ ball z r, y+(R:ℂ)*w ∉ body c) :
    dist x (g z) ≤ 2*‖deriv g 0‖ ∧
      ∀ v ∈ body c, r*‖deriv g 0‖/128 < dist v (g z) := by
  have e : ‖z‖ < 1 := by linarith
  have L : ball z r ⊆ disk := by
    intro w m
    rw [disk,mem_ball]
    have k := dist_triangle w z 0
    simp only [dist_zero_right] at k ⊢
    linarith [mem_ball.mp m]
  constructor
  · rw [← d,dist_comm,dist_eq_norm]
    apply (Univalent.growth l.ana l.inj e).trans
    rw [div_le_iff₀ (by positivity : 0 < (1-‖z‖)^2)]
    have j : ‖z‖ ≤ 2*(1-‖z‖)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right j (norm_nonneg (deriv g 0))]
  intro v m
  by_contra! h
  have q := (Univalent.reverse_growth l.ana l.inj e).2
  have t : ‖deriv g 0‖ ≤ 16*‖deriv g z‖ := by
    linarith [mul_le_mul_of_nonneg_right a.le (norm_nonneg (deriv g 0))]
  have s := l.inj.deriv_ne_zero isOpen_ball Charts.center_mem (l.ana _ Charts.center_mem)
  have j : 0 < r*‖deriv g 0‖ := mul_pos p (norm_pos_iff.mpr s)
  obtain ⟨w,F,rfl⟩ := koebe_quarter' (l.ana.mono L) (l.inj.mono L)
    (mem_ball.mpr (show dist v (g z) < r*‖deriv g z‖/4 by
      linarith [mul_le_mul_of_nonneg_left t p.le]))
  apply b w F
  rw [← l.solves _ (L F)]
  exact Tip.bounded.advance m n

/-- No point with arbitrarily late univalent pullbacks on a single
fixed scale can be thick for the global filled Julia set on its frontier. -/
public theorem thin (h : c ∈ M) (a : x ∈ frontier (body c)) (p : 0 < R) (u : R ≤ 1)
    (t : ∀ N : ℕ, ∃ (n : ℕ) (g : ℂ → ℂ), N ≤ n ∧
      Pullback c ((quad c)^[n] x) n R g ∧ g 0 = x) : ¬ ThickAt (body c) x := by
  intro H
  obtain ⟨r,P,A,B⟩ := holes h p
  obtain ⟨K,d⟩ := exists_nat_gt (256/r)
  obtain ⟨δ,D,F⟩ := H K
  obtain ⟨N,M⟩ := late h a D
  obtain ⟨n,g,q,l,e⟩ := t N
  have j := M _ q _ _ u l e
  obtain ⟨z,m,f⟩ := B _ (edge_image h a n)
  obtain ⟨b,L⟩ := pulled_hole l e P A m f
  have G := norm_pos_iff.mpr
    (l.inj.deriv_ne_zero isOpen_ball Charts.center_mem (l.ana _ Charts.center_mem))
  have E : r*‖deriv g 0‖/128 ≤ δ := by
    linarith [mul_le_of_le_one_left G.le (show r ≤ 1 by linarith)]
  have J : dist x (g z) ≤ K * (r*‖deriv g 0‖/128) := by
    linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ P).mp d) G]
  obtain ⟨v,Y,T⟩ := F _ (by positivity) E _ J
  exact (L _ Y).not_ge T

/-- **Dynamical capture at one fixed renormalization.** For any
quadratic-like restriction containing the critical orbit of the return,
planar almost every point on the original Julia set eventually enters
the little filled Julia set. No disjointness of translates is required. -/
public theorem ae_captured (s : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U) (p : 0 < q) :
    ∀ᵐ x : ℂ, x ∈ frontier (body c) →
      ∃ m : ℕ, (quad c)^[m] x ∈ filled ((quad c)^[q]) U := by
  have h := parameter s z p
  have k := (body_compact h).isClosed
  obtain ⟨R,P,A,B⟩ := disks s z p
  filter_upwards [(ae_restrict_iff' k.measurableSet).mp (thick_ae (body c))] with x T
  intro a
  by_contra! L
  have b := k.frontier_subset a
  exact thin h a P A (B x ⟨b,L⟩) (T b)

end
end MandelbrotArea.Periods.Renorm.Capture
