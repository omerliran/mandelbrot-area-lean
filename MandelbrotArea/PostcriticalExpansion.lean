module

public import MandelbrotArea.CriticalPassage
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
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Expansion along the postcritical orbit in the nonrecurrent case

Every disk chart containing a postcritical point is univalent.
Near a boundary point, compare its derivative with that of a
preimage of one chosen escaping value. This argument also works
on the closure of the postcritical orbit by continuity.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

public lemma region (h : c ∈ M) : Region c (body c) :=
  ⟨(body_compact h).isClosed,exterior (body_compact h) (body_full c),
    fun i ↦ by rw [← zero_start]; exact forward (origin h) _,Separation.far⟩

public structure Shield (c : ℂ) (U : Set ℂ) : Prop where
  mem : c ∈ M
  space : IsOpen U
  around : body c ⊆ U
  uniform : ∀ n, UniformAt c U n
  once : ∀ n y r g, Guard U y r → Pullback c y n r g →
    c ∈ g '' disk → ∀ i, critical (i+1) c ∉ g '' disk

public structure Control (c : ℂ) (U : Set ℂ) : Prop extends Shield c U where
  returns : InfiniteReturns c

public theorem control (h : InfiniteReturns c) (p : 0 < δ)
    (v : ∀ i, δ ≤ ‖critical i c‖) : ∃ U, Control c U := by
  obtain ⟨U,a,b,d,e⟩ := once h p v
  exact ⟨U,⟨h.exceptional_mem.1,a,b,d,e⟩,h⟩

namespace Shield

variable (s : Shield c U)
include s

public lemma guard (h : y ∈ body c) : ∃ r, Guard U y r := by
  obtain ⟨r,p,u⟩ := Metric.isOpen_iff.mp s.space _ (s.around h)
  exact ⟨r/2,half_pos p,by rwa [mul_div_cancel₀ r (by norm_num : (2:ℝ) ≠ 0)]⟩

public lemma simple (h : Cover c y n r g) (a : Guard U y r) (u : x ∈ g '' disk)
    (t : x ∈ post c) : Pullback c y n r g := by
  rcases h.form with d|⟨⟨j,b,k,_,f,l,v,q⟩,_⟩
  · exact d
  obtain ⟨i,rfl⟩ := t
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  apply (s.once _ _ _ _ a l v (j+i) _).elim
  have d := q u
  change (quad c)^[j+1] (critical i c) ∈ f '' disk at d
  rwa [critical_eq,← iterate_add_apply,show j+1+i=j+i+1 by omega,← critical_eq] at d

public lemma on_post (h : x ∈ post c) (u : Guard U ((quad c)^[n] x) r) :
    ∃ g, Pullback c ((quad c)^[n] x) n r g ∧ g 0 = x := by
  obtain ⟨g,b,m⟩ := s.uniform n _ _ u x (mem_ball_self u.1)
  have v := s.simple b u m h
  obtain ⟨z,d,e⟩ := m
  have t := v.solves z d
  rw [e,eq_comm,add_eq_left] at t
  have a : z = 0 := (mul_eq_zero.mp t).resolve_left (Complex.ofReal_ne_zero.mpr u.1.ne')
  exact ⟨g,v,a ▸ e⟩

public lemma grows_near (b : y ∈ frontier (body c)) (p : 0 < B) :
    ∃ r, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ closure (post c),
      dist (point c x n) y < r → B ≤ ‖mulAt c x n‖ := by
  obtain ⟨r,u,k⟩ := s.guard ((body_compact s.mem).isClosed.frontier_subset b)
  have h : 0 < r/8 := by positivity
  obtain ⟨t,d,v⟩ := escape_near b h
  refine ⟨r/8,h,?_⟩
  filter_upwards [(region s.mem).large s.mem v (16*B) (by positivity)] with n a x hx l
  by_contra! e
  have j : Continuous (fun z ↦ ‖mulAt c z n‖) :=
    (weight_continuous n).norm.comp (continuous_const.prodMk continuous_id)
  have g : IsOpen {z | dist (point c z n) y < r/8 ∧ ‖mulAt c z n‖ < B} :=
    (isOpen_lt ((cont_point c n).dist continuous_const) continuous_const).inter
      (isOpen_lt j continuous_const)
  obtain ⟨z,⟨q,o⟩,f⟩ := mem_closure_iff.mp hx _ g ⟨l,e⟩
  have G : Guard U (point c z n) (r/2) := by
    refine ⟨half_pos u,fun w m ↦ k (mem_ball.mpr ?_)⟩
    linarith [mem_ball.mp m,dist_triangle w (point c z n) y]
  obtain ⟨g,F,t₀⟩ := s.on_post f G
  obtain ⟨w,_,i,m⟩ := F.locate (v:=t) (by
    change dist t (point c z n) ≤ _
    linarith [dist_triangle_right t (point c z n) y,mem_ball.mp d])
  rw [t₀] at m
  linarith [a _ i]

end Shield

end
end MandelbrotArea.Periods.Renorm.Recurrence
