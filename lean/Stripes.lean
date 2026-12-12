import Mass

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section


variable (a b c : Mix) {A B : Set Corner}

def blend (s : ℝ) (A B : Set Corner) (x : Corner) := (1-s)*pay A x + s*pay B x

lemma flat_line (l : Bool → Corner) (t : Bool) (ha : ∀x, l x ∈ A → x=t)
    (hb : ∀x, l x ∈ B → x≠t) (h : ∀ x y, l x ∈ A → l y ∈ B → False) :
    a.mean (fun x => blend (a.weight t) A B (l x)) ≤ (1-a.weight t)*a.weight t := by
  have na : l (!t) ∉ A := fun e => Bool.not_ne_self t (ha _ e)
  have nb : l t ∉ B := fun e => hb _ e rfl
  have u := mul_nonneg (sub_nonneg.mpr a.hi) a.lo
  by_cases v : l t ∈ A
  · have w : l (!t) ∉ B := h _ _ v
    cases t <;> simp [pay,blend,Mix.weight,Mix.mean] at na nb v w ⊢ <;>
      simp [na,nb,v,w] <;> linarith
  · by_cases w : l (!t) ∈ B <;> cases t <;>
      simp [pay,blend,Mix.weight,Mix.mean] at na nb v w ⊢ <;>
      simp [na,nb,v,w] <;> linarith

lemma stripe_score (h : Away A B) (f : Corner → Bool) (hs : Stripe A B f)
    (l : Corner → Corner) (proj : ∀ x, f (l x)=x.1)
    (near : ∀ x x' y z, ¬ Far (l (x,y,z)) (l (x',y,z))) :
    ∃ s ∈ Icc (0:ℝ) 1, exp3 a b c (fun x => blend s A B (l x)) ≤ (1-s)*s := by
  obtain ⟨t,ha,hb⟩ := hs
  refine ⟨_,a.range t,?_⟩
  unfold exp3
  apply le_trans _ (c.const ((1-a.weight t)*a.weight t)).le
  apply c.mono; intro z
  apply le_trans _ (b.const ((1-a.weight t)*a.weight t)).le
  apply b.mono; intro y
  apply flat_line a (fun x => l (x,y,z)) t
  · intro x u; exact (proj (x,y,z)).symm.trans (ha _ u)
  · intro x u w; exact hb _ u ((proj (x,y,z)).trans w)
  · intro x x' u v; exact near _ _ _ _ (h _ u _ v)

lemma swap12 (f : Corner → ℝ) :
    exp3 b a c (fun x => f (x.2.1,x.1,x.2.2)) = exp3 a b c f := by
  simp only [exp3,Mix.mean]; ring

lemma swap13 (f : Corner → ℝ) :
    exp3 c b a (fun x => f (x.2.2,x.2.1,x.1)) = exp3 a b c f := by
  simp only [exp3,Mix.mean]; ring

lemma mix_mass (s : ℝ) :
    exp3 a b c (blend s A B) = (1-s)*mass a b c A+s*mass a b c B := by
  simp only [mass,exp3,Mix.mean,blend]; ring

theorem wide (h : Away A B) (ha : A.Nontrivial) (hb : B.Nontrivial) :
    min (mass a b c A) (mass a b c B) ≤ 1/4 := by
  obtain ⟨s,hs,u⟩ : ∃ s ∈ Icc (0:ℝ) 1, exp3 a b c (blend s A B) ≤ (1-s)*s := by
    rcases separated h ha hb with e|e|e
    · exact stripe_score a b c h _ e id (fun _ => rfl) (by simp [Far])
    · obtain ⟨s,hs,t⟩ := stripe_score b a c h _ e (fun x => (x.2.1,x.1,x.2.2))
        (fun _ => rfl) (by simp [Far])
      rw [swap12] at t
      exact ⟨s,hs,t⟩
    · obtain ⟨s,hs,t⟩ := stripe_score c b a h _ e (fun x => (x.2.2,x.2.1,x.1))
        (fun _ => rfl) (by simp [Far])
      rw [swap13] at t
      exact ⟨s,hs,t⟩
  rw [mix_mass] at u
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (mass a b c A) (mass a b c B))
    (sub_nonneg.mpr hs.2)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (mass a b c A) (mass a b c B)) hs.1
  linarith only [u,h1,h2,sq_nonneg (s-1/2)]

theorem cube_bound (h : Away A B) {r : ℝ} (hr : Root r) :
    min (mass a b c A) (mass a b c B) ≤ beta r := by
  by_contra! k
  have u := lt_min_iff.mp k
  rcases Set.subsingleton_or_nontrivial A with ha|ha
  · exact (thin a b c h ha hr u.1).not_gt u.2
  rcases Set.subsingleton_or_nontrivial B with hb|hb
  · exact (thin a b c h.symm hb hr u.2).not_gt u.1
  exact ((wide a b c h ha hb).trans (quarter hr).le).not_gt k

end
#print axioms stripe_score
#print axioms wide
#print axioms cube_bound
end Dicey
