import Threshold

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

lemma mono_beta : MonotoneOn beta (Icc 0 1) := by
  intro x hx y hy xy
  have h₁ := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h₂ := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  have h₃ := sq_nonneg (y-x)
  have h₄ : 0 ≤ 3*(x+y)-2*(x^2+x*y+y^2) := by linarith
  unfold beta
  linarith only [mul_nonneg (sub_nonneg.mpr xy) h₄]

lemma quarter {a : ℝ} (ha : Root a) : 1/4 < beta a := by
  have c : (1/3:ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have t : 1/3 ≤ a := by
    by_contra! k
    have t := decreasing ha.1 c k
    rw [ha.2] at t
    norm_num [poly] at t
  exact lt_of_lt_of_le (by norm_num [beta]) (mono_beta c ha.1 t)

lemma amgm {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (eq : a*b*c=t^3) : 3*t ≤ a+b+c := by
  by_cases h : 0 < b*c
  · let s := Real.sqrt (b*c)
    have hp : 0 < s := Real.sqrt_pos.mpr h
    have hs : s^2 = b*c := Real.sq_sqrt h.le
    have bs : 2*s ≤ b+c := by
      by_contra! e
      have := pow_lt_pow_left₀ e (add_nonneg hb hc) (by decide : (2:ℕ) ≠ 0)
      nlinarith [sq_nonneg (b-c)]
    have q : 0 ≤ (s-t)^2*(2*s+t) := by positivity
    have f : 0 ≤ s^2*(a+2*s-3*t) := by
      have u : a*s^2=t^3 := by rw [hs,←mul_assoc,eq]
      linarith only [q,u]
    have v := nonneg_of_mul_nonneg_right f (sq_pos_of_pos hp)
    linarith
  · have u := le_antisymm (le_of_not_gt h) (mul_nonneg hb hc)
    rw [mul_assoc,u,mul_zero] at eq
    have p : t=0 := by
      by_contra k; exact (pow_ne_zero 3 k) eq.symm
    rw [p,mul_zero]; positivity

/-- A singleton winning corner has probability xyz. Every opposite
winner differs in at least two bits. Its total mass is at most the final
left hand side. -/
theorem singleton_numeric {a x y z : ℝ} (ha : Root a)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (big : beta a < x*y*z) : 1-x*y-x*z-y*z+2*x*y*z ≤ beta a := by
  have xp := hx.1
  have yp := hy.1
  have zp := hz.1
  have cap : x*y*z ≤ 1 := by
    have h : x*y ≤ 1 := by simpa only [one_mul] using mul_le_mul hx.2 hy.2 yp zero_le_one
    simpa only [one_mul] using mul_le_mul h hz.2 zp zero_le_one
  rw [balance ha] at big
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc' (f:=fun t : ℝ => -(t^3))
    (show 1-a ≤ 1 from sub_le_self _ ha.1.1) (by fun_prop)
    (show -(x*y*z) ∈ Icc (-(1:ℝ)^3) (-(1-a)^3) by
      exact ⟨by simpa using neg_le_neg cap,neg_le_neg big.le⟩)
  change -(s^3) = _ at e
  have t := neg_injective e
  have m := amgm (a:=x*y) (b:=x*z) (c:=y*z) (t:=s^2)
    (by positivity) (by positivity) (by positivity) (sq_nonneg _)
    (by rw [←pow_mul,show (2*3:ℕ)=3*2 by decide,pow_mul,t];ring)
  have hr : 1-s ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hs.2,sub_le_self _ ((sub_nonneg.mpr ha.1.2).trans hs.1)⟩
  have u := mono_beta hr ha.1 (by linarith [hs.1])
  unfold beta at u ⊢
  linarith only [m,u,t]

end
#print axioms quarter
#print axioms singleton_numeric
end Dicey
