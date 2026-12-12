import OddProb
import Threshold

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

variable {E I : Type} [Fintype E] [Fintype I]

def bias : Option I → ℝ
  | none => 2254/4451
  | some _ => 1/2

/-- The complete team has one triangle, one distinguished pair and
as many further disjoint pairs as there are elements of I. -/
lemma people : Fintype.card (Triple (Option I)) = 5 + 2*Fintype.card I := by
  simp only [Triple,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  omega

theorem outcomes (d : Keys (Option I) ↪ E) :
    (cubes E).real (allH (play d (7/20) bias)) = gain*(1/2)^Fintype.card I ∧
    (cubes E).real (allT (play d (7/20) bias)) = gain*(1/2)^Fintype.card I := by
  have ha : (7/20:ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have hb (i : Option I) : bias i ∈ Icc 0 1 := by cases i <;> norm_num [bias,mem_Icc]
  constructor
  · rw [heads d ha hb,Fintype.prod_option]
    simp only [bias,Finset.prod_const,Finset.card_univ,gain]; ring
  · rw [tails d ha hb,Fintype.prod_option]
    simp only [bias,Finset.prod_const,Finset.card_univ,gain,
      show (1:ℝ)-1/2=1/2 by norm_num]; ring

theorem odd (g : Network E (Triple (Option I))) (h : g.full) {a : ℝ} (ha : Root a) :
    ∃ s, Legal g s ∧ value s=gain*(1/2)^Fintype.card I ∧
      beta a*(1/2)^(Fintype.card I+1) < value s := by
  obtain ⟨d,hd⟩ := pickOdd g h
  obtain ⟨p,q⟩ := outcomes d
  have v : value (play d (7/20) bias) = gain*(1/2)^Fintype.card I := by
    rw [value,p,q,min_self]
  refine ⟨_,legalOdd g d hd _ _,v,?_⟩
  rw [v,pow_succ,←mul_assoc,mul_right_comm]
  exact mul_lt_mul_of_pos_right (by linarith only [beats ha]) (by positivity)

/-- The fair-pair extension of the published triangle strategy. -/
theorem original (d : Keys I ↪ E) {a : ℝ} (ha : Root a) :
    value (play d a (fun _ => 1/2))=beta a*(1/2)^Fintype.card I := by
  have hb (_ : I) : (1/2:ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  rw [value,heads d ha.1 hb,tails d ha.1 hb,←balance ha]
  change min _ (beta a * _) = _
  simp only [show (1:ℝ)-1/2=1/2 by norm_num, Finset.prod_const,Finset.card_univ,min_self]

theorem five (g : Network E (Triple (Option (Fin 0)))) (h : g.full) {a : ℝ} (ha : Root a) :
    ∃ s, Legal g s ∧ value s=2476019/17804000 ∧ beta a/2 < value s := by
  obtain ⟨s,hs,v,_⟩ := odd g h ha
  have hv : value s = gain := by simpa using v
  exact ⟨s,hs,hv,hv.symm ▸ beats ha⟩

end
#print axioms people
#print axioms outcomes
#print axioms original
#print axioms odd
#print axioms five
end Dicey
