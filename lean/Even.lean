import Finner

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

variable {V E I : Type} [Fintype E]

omit [Fintype E] in
lemma switch {g : Network E V} {s : V → Set (E → ℝ)} (h : Legal g s) :
    Legal g (fun i => (s i)ᶜ) := by
  exact ⟨fun i => (h.1 i).compl,fun i x y k => not_congr (h.2 i x y k)⟩

/-- No assumption on the pair incidence graph apart from distinct endpoints. -/
theorem upper [Fintype V] {g : Network E V} {s : V → Set (E → ℝ)} (h : Legal g s) :
    value s ^ 4 ≤ (1/4:ℝ)^Fintype.card V := by
  have p := joint h
  have q : ((cubes E).real (allT s))^2 ≤ ∏ i, (cubes E).real ((s i)ᶜ) := joint (switch h)
  have nv : (0:ℝ) ≤ value s := le_min measureReal_nonneg measureReal_nonneg
  have p' := (pow_le_pow_left₀ nv (min_le_left _ _) 2).trans p
  have q' := (pow_le_pow_left₀ nv (min_le_right _ _) 2).trans q
  have u := mul_le_mul p' q' (sq_nonneg _) ((sq_nonneg _).trans p')
  rw [←pow_add,←Finset.prod_mul_distrib] at u
  refine u.trans ?_
  rw [←Finset.card_univ,←Finset.prod_const]
  apply Finset.prod_le_prod
  · exact fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg
  · intro i _
    rw [measureReal_compl (h.1 i),show (cubes E).real univ=1 by simp [measureReal_def]]
    nlinarith [sq_nonneg ((cubes E).real (s i)-1/2)]

variable [Fintype I]

theorem pair_value (g : Network E (I × Bool)) (h : g.full) :
    ∃ s, Legal g s ∧ value s=(1/2)^Fintype.card I := by
  obtain ⟨d,k⟩ := g.picks h (fun i : I => (i,false)) (fun i => (i,true))
    (by simp) (by simp)
  let s := fun p : I × Bool => {x : E → ℝ | x (d p.1) ≤ 1/2}
  refine ⟨s,?_,?_⟩
  · constructor
    · exact fun _ => measurableSet_le (measurable_pi_apply _) measurable_const
    · rintro ⟨i,b⟩ x y w
      have hi : g.inc (d i) (i,b) := by
        cases b
        · exact (k i).1
        · exact (k i).2
      change x (d i) ≤ _ ↔ y (d i) ≤ _
      rw [w _ hi]
  · have hn : allH s=box d (fun _ => Iic (1/2)) := by
      ext; simp [box,s,allH,Prod.forall]
    have tn : allT s=box d (fun _ => Ioi (1/2)) := by
      ext; simp [box,s,allT,Prod.forall]
    rw [value,hn,tn,box_measure,box_measure]
    have z : (0:ℝ) ≤ 1/2 := by norm_num
    have t : (1:ℝ)/2 ≤ 1 := by norm_num
    simp only [die_left z t,die_right z t, show (1:ℝ)-1/2=1/2 by norm_num,
      Finset.prod_const,Finset.card_univ,min_self]

theorem even (g : Network E (I × Bool)) (h : g.full) :
    IsGreatest {v : ℝ | ∃ s, Legal g s ∧ value s=v} ((1/2)^Fintype.card I) := by
  refine ⟨pair_value g h,?_⟩
  rintro _ ⟨s,k,rfl⟩
  have a := upper k
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm, pow_mul,
    show ((1/4:ℝ)^2)=(1/2:ℝ)^4 by norm_num,←pow_mul,Nat.mul_comm,pow_mul] at a
  by_contra! z
  exact not_lt.mpr a (pow_lt_pow_left₀ z (by positivity) (by decide))

end
#print axioms upper
#print axioms pair_value
#print axioms even
end Dicey
