import OddSupport

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

variable {I E : Type}

lemma hEvent (d : Keys I ↪ E) (a : ℝ) (b : I → ℝ) :
    allH (play d a b) = rect d (Ioi a) (Ioi a) (Ioi a) (fun i => Iic (b i)) := by
  ext x
  simp only [allH,mem_ofPred_eq,Sum.forall,Prod.forall,three,play,mem_rect,mem_Ioi,mem_Iic,
    show (0+2 : Fin 3) = 2 by decide, show (1+2 : Fin 3) = 0 by decide,
    show (2+2 : Fin 3) = 1 by decide]
  tauto

lemma tEvent (d : Keys I ↪ E) (a : ℝ) (b : I → ℝ) :
    allT (play d a b) = rect d (Iic a) (Iic a) univ (fun i => Ioi (b i)) ∪
       (rect d (Iic a) (Ioi a) (Iic a) (fun i => Ioi (b i)) ∪
        rect d (Ioi a) (Iic a) (Iic a) (fun i => Ioi (b i))) := by
  ext x
  simp only [allT,mem_ofPred_eq,Sum.forall,Prod.forall,three,play,mem_rect,mem_Ioi,mem_Iic,
    show (0+2 : Fin 3) = 2 by decide,show (1+2 : Fin 3) = 0 by decide,
    show (2+2 : Fin 3) = 1 by decide,mem_union,mem_univ,←not_lt,not_not,forall_const]
  tauto

variable [Fintype I] [Fintype E]

theorem heads (d : Keys I ↪ E) {a : ℝ} {b : I → ℝ}
    (ha : a ∈ Icc 0 1) (hb : ∀ i, b i ∈ Icc 0 1) :
    (cubes E).real (allH (play d a b)) = (1-a)^3 * ∏ i, b i := by
  rw [hEvent,rect_measure,die_right ha.1 ha.2]
  simp only [die_left (hb _).1 (hb _).2]; ring

theorem tails (d : Keys I ↪ E) {a : ℝ} {b : I → ℝ}
    (ha : a ∈ Icc 0 1) (hb : ∀ i, b i ∈ Icc 0 1) :
    (cubes E).real (allT (play d a b)) = (3*a^2-2*a^3) * ∏ i, (1-b i) := by
  let D := fun i => Ioi (b i)
  have dm (i) : MeasurableSet (D i) := measurableSet_Ioi
  have m₁ := rect_meas d (measurableSet_Iic (a:=a)) (measurableSet_Ioi (a:=a)) (measurableSet_Iic (a:=a)) dm
  have m₂ := rect_meas d (measurableSet_Ioi (a:=a)) (measurableSet_Iic (a:=a)) (measurableSet_Iic (a:=a)) dm
  have dj : Disjoint (rect d (Iic a) (Ioi a) (Iic a) D)
      (rect d (Ioi a) (Iic a) (Iic a) D) := by
    rw [disjoint_left]
    intro x p q
    simp only [mem_rect,mem_Ioi,mem_Iic] at p q
    exact not_lt.mpr p.1 q.1
  have dk : Disjoint (rect d (Iic a) (Iic a) univ D)
      (rect d (Iic a) (Ioi a) (Iic a) D ∪ rect d (Ioi a) (Iic a) (Iic a) D) := by
    rw [disjoint_left]
    intro x p q
    simp only [mem_rect,mem_Iic] at p
    simp only [mem_union,mem_rect,mem_Ioi,mem_Iic] at q
    exact q.elim (fun t => not_lt.mpr p.2.1 t.2.1) (fun t => not_lt.mpr p.1 t.1)
  rw [tEvent,measureReal_union dk (m₁.union m₂),measureReal_union dj m₂,
      rect_measure,rect_measure,rect_measure,die_left ha.1 ha.2,die_right ha.1 ha.2]
  have u : die.real univ=1 := by simp [measureReal_def]
  simp only [D,u,die_right (hb _).1 (hb _).2]; ring

end
#print axioms heads
#print axioms tails
end Dicey
