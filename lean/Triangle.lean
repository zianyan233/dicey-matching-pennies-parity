import Slice
import Stripes
import Odd

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section


def unpack (a b c : Mix) (u : Corner) : X 3 :=
  put (a.roll u.1) (put (b.roll u.2.1) (put (c.roll u.2.2) (fun _ => 0)))

lemma zero_expectation (F : X 0 → ℝ) : (∫ y, F y ∂cubes (Fin 0)) = F (fun _ => 0) := by
  have eq : F = fun _ => F (fun _ => 0) := funext fun _ => congrArg F (Subsingleton.elim _ _)
  conv => lhs; rw [eq]
  simp

lemma nice_set {n : ℕ} {A : Set (X n)} (m : MeasurableSet A) :
    Nice (A.indicator (1 : X n → ℝ)) := by
  refine ⟨measurable_one.indicator m,?_,?_⟩
  · intro x; by_cases h : x ∈ A <;> simp [h]
  · intro x; by_cases h : x ∈ A <;> simp [h]

lemma unpack_mass (a b c : Mix) (A : Set (X 3)) :
    slice c (slice b (slice a (A.indicator 1))) (fun _ => 0) =
      mass a b c (unpack a b c ⁻¹' A) := by
  have eq : pay (unpack a b c ⁻¹' A) = fun u => (A.indicator (1:X 3 → ℝ)) (unpack a b c u) := by
    funext x; simp [pay,indicator]
  rw [mass,eq]
  rfl

theorem reduce_three {A B : Set (X 3)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {r : ℝ} (h : r < (cubes (Fin 3)).real A) (k : r < (cubes (Fin 3)).real B) :
    ∃ a b c : Mix, r < mass a b c (unpack a b c ⁻¹' A) ∧ r < mass a b c (unpack a b c ⁻¹' B) := by
  have hf := nice_set ha
  have hg := nice_set hb
  obtain ⟨a,p,q⟩ := compress hf hg (by rw [integral_indicator_one ha];exact h)
    (by rw [integral_indicator_one hb];exact k)
  obtain ⟨b,u,v⟩ := compress (nice_slice a hf) (nice_slice a hg) p q
  obtain ⟨c,i,j⟩ := compress (nice_slice b (nice_slice a hf)) (nice_slice b (nice_slice a hg)) u v
  rw [zero_expectation,unpack_mass] at i j
  exact ⟨a,b,c,i,j⟩

variable {V : Type} {g : Network (Fin 3) V} {s : V → Set (X 3)}

/-- No two outcomes at Hamming distance one or zero can give opposite unanimities. -/
lemma conflict (n : ∀ i j : V, ∃ k, i≠k ∧ j≠k) (h : Legal g s) {u v : X 3}
    (hu : u ∈ allH s) (hv : v ∈ allT s) (e : Fin 3) (t : ∀ i, i≠e → u i=v i) : False := by
  obtain ⟨k,l,r⟩ := n (g.l e) (g.r e)
  have eq : ∀ i, g.inc i k → u i=v i := by
    intro i w
    apply t i
    rintro rfl
    exact w.elim l r
  exact hv k ((h.2 _ _ _ eq).mp (hu k))

lemma unpack1 (a b c : Mix) (x : Corner) : unpack a b c x 1 = b.roll x.2.1 := by
  change unpack a b c x (Fin.succ 0) = _
  simp only [unpack,put_rest,put_first]
lemma unpack2 (a b c : Mix) (x : Corner) : unpack a b c x 2 = c.roll x.2.2 := by
  change unpack a b c x (Fin.succ (Fin.succ 0)) = _
  simp only [unpack,put_rest,put_first]
lemma unpack0 (a b c : Mix) (x : Corner) : unpack a b c x 0 = a.roll x.1 := by simp [unpack]

theorem distance (n : ∀ i j : V, ∃ k, i≠k ∧ j≠k) (h : Legal g s) (a b c : Mix) :
    Away (unpack a b c ⁻¹' allH s) (unpack a b c ⁻¹' allT s) := by
  intro x hx y hy
  have kill := conflict n h (u:=unpack a b c x) (v:=unpack a b c y) hx hy
  refine ⟨?_,?_,?_⟩
  · by_contra! t; apply kill 2
    rw [three]; simp [unpack0,unpack1,t.1,t.2]
  · by_contra! t; apply kill 1
    rw [three]; simp [unpack0,unpack2,t.1,t.2]
  · by_contra! t; apply kill 0
    rw [three]; simp [unpack1,unpack2,t.1,t.2]

theorem triangle_upper [Fintype V] (n : ∀ i j : V, ∃ k, i≠k ∧ j≠k)
    (h : Legal g s) {r : ℝ} (hr : Root r) : value s ≤ beta r := by
  by_contra! big
  obtain ⟨hh,ht⟩ := lt_min_iff.mp big
  have hu : MeasurableSet (allH s) := by
    have w : allH s = ⋂ i, s i := by ext; simp [allH]
    rw [w]; exact MeasurableSet.iInter h.1
  have hv : MeasurableSet (allT s) := by
    have w : allT s = ⋂ i, (s i)ᶜ := by ext; simp [allT]
    rw [w]; exact MeasurableSet.iInter fun i => (h.1 i).compl
  obtain ⟨a,b,c,p,q⟩ := reduce_three hu hv hh ht
  exact (cube_bound a b c (distance n h a b c) hr).not_gt (lt_min p q)

theorem triangle (g : Network (Fin 3) (Triple (Fin 0))) (h : g.full) {r : ℝ} (hr : Root r) :
    IsGreatest {v : ℝ | ∃ s, Legal g s ∧ value s=v} (beta r) := by
  obtain ⟨d,hd⟩ := pickOdd g h
  refine ⟨⟨_,legalOdd g d hd r (fun _ => 1/2),by simpa using original d hr⟩,?_⟩
  rintro _ ⟨s,k,rfl⟩
  exact triangle_upper (by decide) k hr

end
#print axioms reduce_three
#print axioms distance
#print axioms triangle_upper
#print axioms triangle
end Dicey
