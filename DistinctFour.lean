import MandelbrotArea.Density
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separating the critical values of the fourth critical orbit polynomial

This is the exceptional finite case in §5 of Distinct.md. The project counts
iterations from the critical value, so `critical 3 c` is the fourth iterate
of zero. The certificate is an inverse modulo the parameter derivative.
-/

namespace MandelbrotArea.Periods.DistinctFour
noncomputable section

private def decode (w : ℂ) : ℂ :=
    10862962571091028807 +
    29792048591319356644 * w +
    203380095533442912336 * w ^ 2 +
    580149969522435188416 * w ^ 3 +
    656904190502001473536 * w ^ 4 +
    784064410119913652224 * w ^ 5 +
    320557721390665433088 * w ^ 6

private def quotient (z : ℂ) : ℂ :=
    10862962571091028807 +
    22771331445283338838 * z +
    122451705807649418462 * z ^ 2 +
    447703606063140280284 * z ^ 3 +
    1151781866682543671374 * z ^ 4 +
    3146078445031258558796 * z ^ 5 +
    8193970091393055149820 * z ^ 6 +
    19629907302525040106584 * z ^ 7 +
    45065502629410535517856 * z ^ 8 +
    98596881324194450030144 * z ^ 9 +
    206701836801881192766176 * z ^ 10 +
    416034308938363568706816 * z ^ 11 +
    800603179983578720760080 * z ^ 12 +
    1475102032109188014250912 * z ^ 13 +
    2607590769308796046333344 * z ^ 14 +
    4422743950561128296629440 * z ^ 15 +
    7194797431771502569578096 * z ^ 16 +
    11222623362509446820399456 * z ^ 17 +
    16783671809799614446351584 * z ^ 18 +
    24066362388287689596171968 * z ^ 19 +
    33072182032229372768802144 * z ^ 20 +
    43502406799454407889661376 * z ^ 21 +
    54680292796621117157620928 * z ^ 22 +
    65550050924318588915189120 * z ^ 23 +
    74770997327620769857332352 * z ^ 24 +
    80909896884455020405814528 * z ^ 25 +
    82714747427488588229481216 * z ^ 26 +
    79449046696522902044878336 * z ^ 27 +
    71216181535880949128764928 * z ^ 28 +
    59110768819929853077048320 * z ^ 29 +
    45041309868268517418542080 * z ^ 30 +
    31213851813444266961668096 * z ^ 31 +
    19471232143535571086247936 * z ^ 32 +
    10804611677521742875185152 * z ^ 33 +
    5258091712604645933641728 * z ^ 34 +
    2204337084268396540649472 * z ^ 35 +
    777376265765748138688512 * z ^ 36 +
    223135722017085151739904 * z ^ 37 +
    49721507816330246160384 * z ^ 38 +
    8003925605973177532416 * z ^ 39 +
    821429161063580172288 * z ^ 40 +
    40069715173833179136 * z ^ 41

private lemma derivative (z : ℂ) :
    deriv (critical 3) z =
      8*z^7 + 28*z^6 + 36*z^5 + 30*z^4 + 20*z^3 + 6*z^2 + 2*z + 1 := by
  have h₀ : HasDerivAt (critical 0) 1 z := hasDerivAt_id z
  have h₁ := (h₀.pow 2).add h₀
  have h₂ := (h₁.pow 2).add h₀
  have h₃ := (h₂.pow 2).add h₀
  exact h₃.deriv.trans (by simp only [critical, Pi.add_apply, Pi.pow_apply, id_eq]; ring)

set_option maxHeartbeats 1600000 in
private lemma recover {z : ℂ} (hz : deriv (critical 3) z = 0) :
    14705207996146039808 * z = -decode (critical 3 z) := by
  have h : decode (critical 3 z) + 14705207996146039808 * z =
      quotient z * deriv (critical 3) z := by
    rw [derivative]
    simp only [critical, id_eq, decode, quotient]
    ring
  rw [hz, mul_zero, add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Different critical points of the fourth orbit polynomial have different images. -/
theorem injectiveOn :
    Set.InjOn (critical 3) {z : ℂ | deriv (critical 3) z = 0} := by
  intro z hz w hw h
  apply mul_left_cancel₀ (show (14705207996146039808 : ℂ) ≠ 0 by norm_num)
  rw [recover hz, recover hw, h]

end
end MandelbrotArea.Periods.DistinctFour

#print axioms MandelbrotArea.Periods.DistinctFour.injectiveOn
