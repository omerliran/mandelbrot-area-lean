module

public import MandelbrotArea.RescaleTrace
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
# Bound the number of contacting branches in the absence of a hierarchy
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity Schottky Contacts Contacts.Folds
variable {D : ℝ}

@[expose] public def marks (c : ℂ) (n : ℕ) (R r : ℝ) : Set ℂ :=
  {x | ∃ g, Pull c R n g ∧ g c = x ∧ ∃ z ∈ ball c r, g z = z}

public lemma marks_zero (h : x ∈ marks c n R r) (p : 0 < R) :
    (quad c)^[n] x = 0 := by
  obtain ⟨g,t,rfl,_⟩ := h
  exact t.ends _ (mem_ball_self p)

/-- Two distinct terminal zeros, one with a buffer from every
earlier zero and with parameter distance on the minimum scale. -/
@[expose] public def PairAt (c : ℂ) (n : ℕ) (K M d A : ℝ) (x y : ℂ) :=
  0 < d ∧ 1 ≤ A ∧
    (∀ z ∈ zeros c n, d ≤ dist z c) ∧
    (quad c)^[n] x = 0 ∧ dist x c ≤ K*d ∧
    (∀ z, Earlier c n z → dist c z ≤ A * dist x z) ∧
    (quad c)^[n] y = 0 ∧ y ≠ x ∧ M*A*dist y x < d

@[expose] public def NearPair (c : ℂ) (n : ℕ) (K M : ℝ) :=
  ∃ d A x y, PairAt c n K M d A x y

@[expose] public def MarkedPair (c : ℂ) (n : ℕ) (K M R r : ℝ) :=
  ∃ d A x y, x ∈ marks c n R r ∧ PairAt c n K M d A x y

public theorem count_or_marked (L : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ℝ, 0 < M → ∃ q : ℕ,
      ∀ {c : ℂ} {R D r : ℝ} {n : ℕ}, c ∈ exceptional →
        0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*L →
        clear c R n → clear c (2*D) (n+1) → ¬ MarkedPair c n K M R r → Few c r n q := by
  classical
  obtain ⟨K,a,loc⟩ := Contacts.locate L
  obtain ⟨A,b,buff⟩ := buffer L
  refine ⟨K,a,?_⟩
  intro M pos
  have vp := one_pos.trans_le b
  let η := (M*A)⁻¹
  have y : 0 < η := by unfold η; positivity
  obtain ⟨m,v⟩ := capacity K y
  obtain ⟨j,u⟩ := capacity L Contacts.width_pos
  refine ⟨m*j,?_⟩
  intro c R D r n _ d p l g t t' z
  have o : 0 < R := by linarith
  obtain ⟨w,w',r',low⟩ := least_zero t' (by positivity)
  let S := marks c n R r
  have f : S.Finite := (zeros_finite c n).subset
    (fun x h ↦ ⟨n,le_rfl,marks_zero h o⟩)
  have near (x) (i : x ∈ S) : dist x c ≤ K*dist w c := by
    obtain ⟨Y,m,rfl,x,j,h⟩ := i
    exact loc d l g t t' m (ball_subset_closedBall j) h w'
  have far (x) (i : x ∈ S) (y) (j : y ∈ S) (a' : x ≠ y) :
      η*dist w c ≤ dist x y := by
    by_contra! bad
    rw [show η = (M*A)⁻¹ from rfl,lt_inv_mul_iff₀ (by positivity)] at bad
    apply z
    refine ⟨_,_,y,x,j,r',b,low,marks_zero j o,near y j,?_,marks_zero i o,a',bad⟩
    obtain ⟨Y,m,rfl,x,j,h⟩ := j
    exact fun _ q ↦ buff d p l g t m (ball_subset_closedBall j) h q
  let I := f.toFinset
  have card : I.card ≤ m := by
    have h := v (fun i : I ↦ i.val) r' (fun x ↦ near _ (f.mem_toFinset.mp x.property))
      (fun x y w ↦ far _ (f.mem_toFinset.mp x.property) _ (f.mem_toFinset.mp y.property)
        (fun e ↦ w (Subtype.ext e)))
    simpa only [Fintype.card_coe] using h
  have hh : Few c r n (I.card*j) := from_list u d (by linarith) g p t
    (fun m x i a ↦ f.mem_toFinset.mpr ⟨_,m,rfl,x,i,a⟩)
  obtain ⟨J,o,y⟩ := hh.level
  exact ⟨hh.free,J,o.trans (Nat.mul_le_mul_right j card),y⟩

public theorem count_or_pair (L : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ℝ, 0 < M → ∃ q : ℕ,
      ∀ {c : ℂ} {R D r : ℝ} {n : ℕ}, c ∈ exceptional →
        0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*L →
        clear c R n → clear c (2*D) (n+1) → ¬ NearPair c n K M → Few c r n q := by
  obtain ⟨K,v,h⟩ := count_or_marked L
  refine ⟨K,v,fun M p ↦ ?_⟩
  obtain ⟨q,u⟩ := h M p
  refine ⟨q,?_⟩
  intro c R D r n s d a l m t g e
  apply u s d a l m t g
  rintro ⟨u,k,x,y,_,v⟩
  exact e ⟨u,k,x,y,v⟩

public theorem bounded_marks (L : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B : ℝ, 144 ≤ B → ∀ k : ℕ, ∃ q : ℕ,
      ∀ {c : ℂ} {R D r : ℝ} {n : ℕ}, c ∈ exceptional →
        0 < D → 0 < r → r + 6*D ≤ R → r ≤ D*L →
        clear c R n → clear c (2*D) (n+1) → ¬ Trace c n K B k → Few c r n q := by
  obtain ⟨K,a,h⟩ := count_or_pair L
  refine ⟨K+1,by linarith,?_⟩
  intro B b k
  obtain ⟨q,u⟩ := h (factor B k) (one_pos.trans_le (factor_one b k))
  refine ⟨q,?_⟩
  intro c R D r n s d p l g t t' z
  apply u s d p l g t t'
  rintro ⟨r,A,x,y,m,e,v,o,w,f,W,j,U⟩
  exact z (trace_pair s m e v o w f W j a b U)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
