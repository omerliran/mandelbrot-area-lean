module

public import MandelbrotArea.RimReturnBarrierChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Earlier preimages separate the critical value from any slow return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Barrier

public lemma access (k : 0 < η) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ {U : Set ℂ} {c x : ℂ} {R : ℝ}, 0 < R →
      IsPreconnected U → c ∈ U → x ∈ U → U ⊆ closedBall c (256*R) →
      ∃ g v, Sheet g ∧ g 0 = c ∧ ‖deriv g 0‖ ≤ 1024*R ∧ ‖v‖ ≤ r ∧
        g v = x ∧ MapsTo g disk (Shape.tube U (η*R)) := by
  obtain ⟨α,r,_,b,d,h⟩ := Shape.scale k
  refine ⟨max (1/2) r,⟨lt_max_of_lt_left (by norm_num),max_lt (by norm_num) d⟩,?_⟩
  intro U c x R t p q y B
  let V := (fun z ↦ z-c) '' U
  have A : IsPreconnected V := p.image _ (continuous_id.sub continuous_const).continuousOn
  have Z : (0:ℂ) ∈ V := ⟨c,q,sub_self _⟩
  have L : V ⊆ closedBall 0 (256*R) := by
    rintro _ ⟨z,g,rfl⟩
    rw [mem_closedBall_zero_iff,← dist_eq_norm]
    exact mem_closedBall.mp (B g)
  obtain ⟨F,f,v,_,H,E,w,N,M⟩ := h (c:=c) t A Z L (mem_image_of_mem _ y)
  let g := fun z ↦ f z + c
  refine ⟨g,v,⟨fun _ s ↦ (H.source.ana _ s).add analyticAt_const,
    fun _ l _ e m ↦ H.source.inj l e (add_right_cancel m)⟩,?_,?_,
    w.trans (le_max_right _ _),?_,?_⟩
  · simp [g,H.base]
  · rw [show deriv g 0 = deriv f 0 from
      ((H.source.ana _ origin).differentiableAt.hasDerivAt.add_const c).deriv]
    exact origin_bound H.source H.bound H.base
  · change f v = x-c at N
    simp [g,N]
  intro z l
  obtain ⟨v,m,w⟩ := E (mem_image_of_mem _ l)
  obtain ⟨_,⟨y,e,rfl⟩,j⟩ := M (ball_subset_ball b.le m)
  refine ⟨y,e,?_⟩
  change dist (f z+c) y < _
  rw [dist_eq_norm,show f z+c-y = f z-(y-c) by ring,← w,← dist_eq_norm]
  exact j

public theorem corridor (s : InfiniteReturns c) (t : 0 < η) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n U m y}, 0 < R → 0 < n → dist (critical n c) c = R →
      ‖dyn c n‖ < δ → IsPreconnected U → c ∈ U → critical n c ∈ U →
      U ⊆ closedBall c (256*R) → (quad c)^[m] y = 0 → dist y c ≤ K*R →
      ∃ j ≤ m+n, ∃ z ∈ Shape.tube U (η*R), (quad c)^[j] z = 0 := by
  obtain ⟨r,⟨p,q⟩,a⟩ := access t
  obtain ⟨δ,b,h⟩ := in_chart s p q k t
  refine ⟨δ,b,?_⟩
  intro R n U m y o l e d P X Y B Z T
  by_cases L : η*R ≤ dist y c
  · obtain ⟨g,v,w,W,A,J,F,M⟩ := a o P X Y B
    obtain ⟨j,I,z,G,H⟩ := h o l e d w W A J F Z L T
    exact ⟨j,I,g z,M G,H⟩
  exact ⟨m,Nat.le_add_right _ _,y,⟨_,X,lt_of_not_ge L⟩,Z⟩

end Barrier

/-- Every corridor from c to a small-derivative return of c has a
nearby preimage of zero by twice that duration minus one. The width
threshold is independent of the period. -/
public theorem Barrier.separates (s : InfiniteReturns c) (t : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n U}, ‖dyn c (n+1)‖ < δ →
      IsPreconnected U → c ∈ U → critical (n+1) c ∈ U →
      U ⊆ closedBall c (256*‖critical n c‖^2) →
      ∃ j ≤ 2*n+1, ∃ z ∈ Shape.tube U (η*‖critical n c‖^2), (quad c)^[j] z = 0 := by
  obtain ⟨δ,d,h⟩ := Barrier.corridor s t (by positivity : (0:ℝ) < 2*10^121)
  refine ⟨δ,d,?_⟩
  intro n U l P X Y B
  have W : Carve.Clearance.Outside c (n+1) (1/2) := by
    intro H _ w m z
    apply s.exceptional_mem.2
    change c ∈ attracting
    rw [← components_cover,← z]
    apply mem_iUnion.mpr
    refine ⟨H,?_⟩
    rw [← Dirichlet.image]
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith only [m]),rfl⟩
  obtain ⟨y,⟨m,k,E⟩,D⟩ := Carve.Clearance.earlier W (by norm_num) le_rfl (Nat.lt_succ_self n)
  have A : dist (critical (n+1) c) c = ‖critical n c‖^2 := by
    rw [critical_eq,iterate_succ_apply',← critical_eq,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  obtain ⟨j,i,z,J,Q⟩ := h (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center n)))
    (Nat.succ_pos n) A l P X Y B E (by linarith only [D])
  exact ⟨j,by omega,z,J,Q⟩

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
