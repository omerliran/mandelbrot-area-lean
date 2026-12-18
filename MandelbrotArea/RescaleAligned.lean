module

public import MandelbrotArea.RescaleTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Transport at every sufficiently late failure of the coverage estimate
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Schottky Contacts Cluster
variable {D H : ℝ}

/-- A window based at a terminal preimage whose orbit is connected
to that of the critical value by a parameter contact. -/
public theorem MarkedPair.transport (k : 144 ≤ B)
    (v : MarkedPair c n K (2*rootCost B) R r)
    (s : clear c R n) (o : 0 < r) (t : Core c R r D H) :
    ∃ w, (quad c)^[n] w = 0 ∧ (∀ z ∈ zeros c n, dist w c ≤ (K+1)*dist z c) ∧
      Transported c w n H ∧ ∃ v L, Window c n w v L (width B) (1/192) := by
  obtain ⟨d,A,x,y,h,p,e,u,z,l,f,g,j,m⟩ := v
  have a := one_pos.trans_le e
  have w : ∀ i < n, ∀ z ∈ ball x (d/A), (quad c)^[i] z ≠ 0 := by
    intro i h z q r
    have o := u z ⟨i,h.le,r⟩
    rw [dist_comm] at o
    have h' := o.trans (f _ ⟨i,h,r⟩)
    rw [dist_comm x] at h'
    exact (mem_ball.mp q).not_ge ((div_le_iff₀' a).mpr h')
  have E : PairAt c n K (rootCost B) d (2*A) x y := by
    refine ⟨p,by linarith only [e],u,z,l,?_,g,j,by linarith only [m]⟩
    intro v b
    linarith only [f _ b,mul_nonneg a.le (dist_nonneg (x:=x) (y:=v))]
  obtain ⟨w',g',z',l',j'⟩ := E.centered k
  have h' : dist w' x ≤ (d/A)/2 := by
    rw [show d/A/2 = d/(2*A) by ring]
    exact (mem_ball.mp g').le
  exact ⟨w',z',l',Rescaling.transport s t o h (div_pos p a) h' w,j'⟩

@[expose] public def travelCost (δ : ℝ) := 2*Contacts.ratio δ

public theorem forced_marked (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ {A M : ℝ}, 0 < A → 0 < M →
        ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
          ∃ R r D, clear c R n ∧ 0 < r ∧ Core c R r D (travelCost δ) ∧
            MarkedPair c n K M R r := by
  obtain ⟨K,u,h⟩ := count_or_marked (Contacts.ratio δ)
  refine ⟨K,u,?_⟩
  intro c s d A M a b
  obtain ⟨m,g⟩ := h M b
  by_contra! v
  apply d
  apply equal_coverage s.2 m (half_pos p) a
  refine v.mono ?_
  rintro n ⟨z,x,f⟩
  obtain ⟨y,t⟩ := gap_at_gain s.2 (p.trans_le x)
  have gap' := t.weaken x
  refine ⟨closest c n,by omega,?_,by rwa [y]⟩
  obtain ⟨R,D,v,l,r,o,j,k⟩ := gap'.core p s.2
  rw [y,Nat.add_sub_cancel] at j k
  apply bunch_of_few gap'.1 _ (center_dist_pos s.2 _) (half_pos p)
  rw [y,Nat.add_sub_cancel]
  apply g s v l r o j k
  intro E
  have T (r' : ℝ) (d' : r'+6*D ≤ R) (h' : r' ≤ D*Contacts.ratio δ) :
      Core c R r' D (travelCost δ) :=
    ⟨v,by linarith only [d',v],by unfold travelCost; linarith only [h']⟩
  exact f R _ D j l (T _ r o) E

public theorem aligned (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ {A B : ℝ}, 0 < A → 100000 ≤ B → 2*K+1 ≤ (2*B^2)^2 →
        ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
          ∃ w i j l, (∀ y ∈ zeros c n, dist w c ≤ K*dist y c) ∧
            Transported c w n (travelCost δ) ∧ Two c w n B i j l := by
  obtain ⟨K,u,h⟩ := forced_marked p
  refine ⟨K+1,by linarith only [u],?_⟩
  intro c s d A B a b e
  have P : 0 < 2*rootCost (lengthScale B) :=
    by linarith only [rootCost_one (lengthScale_large b)]
  filter_upwards [h s d a P] with n g
  intro z x
  obtain ⟨R,r,D,j,l,T,E⟩ := g z x
  obtain ⟨w,W,p',t',v',L',h'⟩ := E.transport (lengthScale_large b) j l T
  obtain ⟨i,i',l',g'⟩ := h'.long_two s b e W p'
  exact ⟨w,i,i',l',p',t',g'⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
