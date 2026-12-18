module

public import MandelbrotArea.BoundedRotation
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
import Ray.Multibrot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform exterior chain rate for the whole Mandelbrot set

It suffices to control lifts from quadratic preimages of a single
escaping point. The set of such parameter and preimage pairs is compact,
and a chain at one pair works with one extra step at all nearby pairs.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

@[expose] public def pairs : Set (ℂ × ℂ) := {w | w.1 ∈ M ∧ quad w.1 w.2 = 5}

public theorem compact_pairs : IsCompact pairs := by
  have h : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  have g : Continuous (fun w : ℂ × ℂ ↦ quad w.1 w.2) :=
    (continuous_snd.pow 2).add continuous_fst
  have t : pairs = (M ×ˢ closedBall 0 3) ∩ {w : ℂ × ℂ | quad w.1 w.2 = 5} := by
    ext w
    constructor
    · rintro ⟨u,d⟩
      refine ⟨⟨u,mem_closedBall_zero_iff.mpr ?_⟩,d⟩
      change w.2^2 + w.1 = 5 at d
      have l := norm_sub_le (5:ℂ) w.1
      rw [← eq_sub_of_add_eq d,norm_pow] at l
      norm_num at l
      nlinarith [show ‖w.1‖ ≤ 2 from critical_bound u 0]
    exact fun h ↦ ⟨h.1.1,h.2⟩
  rw [t]
  exact (h.prod (isCompact_closedBall _ _)).inter_right (isClosed_eq g continuous_const)

public theorem near_pair (h : c ∈ M) (e : quad c x = 5) :
    ∃ N, ∀ᶠ w : ℂ × ℂ in 𝓝 (c,x), w.1 ∈ M → Follow w.1 w.2 5 N := by
  have k : x ∉ body c := fun m ↦ far (c:=c) (e ▸ (show quad c x ∈ body c from forward m 1))
  obtain ⟨n,v⟩ := stable_follow h k far
  obtain ⟨r,p,b⟩ := free_ball k
  refine ⟨1+n,?_⟩
  filter_upwards [(continuous_fst.tendsto (c,x)).eventually (v.and b),
    (continuous_snd.tendsto (c,x)) (ball_mem_nhds _ (show 0 < r/512 by positivity))]
    with w j d t
  have a : dist w.2 x < r/512 := mem_ball.mp d
  refine Follow.trans (short_step t (half_pos p) (fun z u ↦ j.2 (mem_ball.mpr ?_))
    (by rw [dist_comm]; linarith)) (j.1 t)
  linarith [mem_ball.mp u,dist_triangle z w.2 x]

public theorem uniform_rate : ∃ L : ℕ, ∀ c ∈ M, Rate c L := by
  have u : ∃ L, ∀ w ∈ pairs, Follow w.1 w.2 5 L := by
    apply compact_pairs.induction_on (p:=fun S ↦ ∃ L, ∀ w ∈ S, Follow w.1 w.2 5 L)
    · exact ⟨0,fun _ h ↦ h.elim⟩
    · rintro _ _ s ⟨n,k⟩
      exact ⟨n,fun _ h ↦ k _ (s h)⟩
    · rintro _ _ ⟨n,a⟩ ⟨m,d⟩
      exact ⟨max n m,fun _ h ↦ h.elim (fun j ↦ (a _ j).pad far (le_max_left _ _))
        (fun j ↦ (d _ j).pad far (le_max_right _ _))⟩
    rintro ⟨a,z⟩ ⟨k,e⟩
    obtain ⟨n,t⟩ := near_pair k e
    refine ⟨{w | Follow w.1 w.2 5 n},?_,n,fun _ h ↦ h⟩
    filter_upwards [self_mem_nhdsWithin,t.filter_mono nhdsWithin_le_nhds] with w h j using j h.1
  obtain ⟨L,t⟩ := u
  exact ⟨L,fun c h ↦ linear_of h fun z d ↦ t (c,z) ⟨h,d⟩⟩

end
end MandelbrotArea.Periods.Renorm.Separation
