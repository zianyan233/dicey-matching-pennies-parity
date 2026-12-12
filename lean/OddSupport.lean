import Dice

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

abbrev Triple (I : Type) := Fin 3 ⊕ (I × Bool)
abbrev Keys (I : Type) := Fin 3 ⊕ I

variable {I E : Type}

/-- Three cycle edges and one edge for each of the other pairs. -/
def src : Keys I → Triple I
  | .inl j => .inl j
  | .inr i => .inr (i,false)

def dst : Keys I → Triple I
  | .inl j => .inl (j+1)
  | .inr i => .inr (i,true)

theorem pickOdd (g : Network E (Triple I)) (h : g.full) :
    ∃ d : Keys I ↪ E, ∀ a, g.inc (d a) (src a) ∧ g.inc (d a) (dst a) := by
  apply g.picks h
  · rintro (i|i)
    · exact fun e => (by decide : ∀ j : Fin 3, j ≠ j+1) i (Sum.inl.inj e)
    · simp [src,dst]
  · rintro (a|a) (b|b) <;> simp [src,dst]
    · intro h
      rcases h with p|q
      · exact p
      · exact (by decide : ∀ i j : Fin 3, (i=j+1 ∧ i+1=j) → i=j) a b q

def play (d : Keys I ↪ E) (a : ℝ) (b : I → ℝ) : Triple I → Set (E → ℝ)
  | .inl j => {x | a < x (d (.inl j)) ∧ a < x (d (.inl (j+2)))}
  | .inr (i,_) => {x | x (d (.inr i)) ≤ b i}

theorem legalOdd (g : Network E (Triple I)) (d : Keys I ↪ E)
    (h : ∀ i, g.inc (d i) (src i) ∧ g.inc (d i) (dst i)) (a : ℝ) (b : I → ℝ) :
    Legal g (play d a b) := by
  constructor
  · rintro (j|⟨i,_⟩)
    · exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
        (measurableSet_lt measurable_const (measurable_pi_apply _))
    · exact measurableSet_le (measurable_pi_apply _) measurable_const
  · rintro (j|⟨i,k⟩) x y hc
    · have ht : g.inc (d (.inl (j+2))) (.inl j) := by
        have t := (h (.inl (j+2))).2
        rw [dst,show j+2+1=j from (by decide : ∀ k : Fin 3, k+2+1=k) j] at t
        exact t
      change (_ < x _ ∧ _ < x _) ↔ (_ < y _ ∧ _ < y _)
      rw [hc _ (h (.inl j)).1,hc _ ht]
    · have ht : g.inc (d (.inr i)) (.inr (i,k)) := by
        cases k
        · exact (h _).1
        · exact (h _).2
      change x _ ≤ _ ↔ y _ ≤ _
      rw [hc _ ht]

def rect (d : Keys I ↪ E) (A B C : Set ℝ) (D : I → Set ℝ) :=
  box d (Sum.elim (fun j => if j=0 then A else if j=1 then B else C) D)

lemma three (P : Fin 3 → Prop) : (∀ i, P i) ↔ (P 0 ∧ P 1 ∧ P 2) := by
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ]; simp

lemma mem_rect (d : Keys I ↪ E) (A B C : Set ℝ) (D : I → Set ℝ) (x) :
    x ∈ rect d A B C D ↔ x (d (.inl 0)) ∈ A ∧ x (d (.inl 1)) ∈ B ∧
      x (d (.inl 2)) ∈ C ∧ ∀ i, x (d (.inr i)) ∈ D i := by
  simp [rect,box,Sum.forall,three,and_assoc]

variable [Fintype I]
lemma rect_meas (d : Keys I ↪ E) {A B C : Set ℝ} {D : I → Set ℝ}
    (m : MeasurableSet A) (n : MeasurableSet B) (o : MeasurableSet C)
    (p : ∀ i, MeasurableSet (D i)) : MeasurableSet (rect d A B C D) := by
  apply box_meas
  rintro (i|i)
  · simp only [Sum.elim_inl]; split
    · exact m
    · split
      · exact n
      · exact o
  · exact p i

lemma rect_measure [Fintype E] (d : Keys I ↪ E) (A B C : Set ℝ) (D : I → Set ℝ) :
    (cubes E).real (rect d A B C D) =
      die.real A * die.real B * die.real C * ∏ i, die.real (D i) := by
  rw [rect,box_measure,Fintype.prod_sum_type]
  simp [Fin.prod_univ_succ,mul_assoc]

end
#print axioms pickOdd
#print axioms legalOdd
#print axioms rect_measure
end Dicey
