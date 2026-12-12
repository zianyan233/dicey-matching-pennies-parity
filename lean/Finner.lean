import ReadTwo

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

variable {n : ℕ} {E V : Type}

abbrev X (n : ℕ) := Fin n → ℝ

def put (t : ℝ) (x : X n) : X (n+1) := Fin.cons t x

@[simp] lemma put_first (t : ℝ) (x : X n) : put t x 0=t := Fin.cons_zero _ _
@[simp] lemma put_rest (t : ℝ) (x : X n) (i : Fin n) : put t x i.succ=x i :=
  Fin.cons_succ _ _ _

lemma mput : Measurable (fun p : ℝ × X n => put p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i; cases i using Fin.cases
  · simp only [put_first]; exact measurable_fst
  · simp only [put_rest]; exact (measurable_pi_apply _).comp measurable_snd

lemma decompose {F : X (n+1) → ℝ} (h : Nice F) :
    (∫ x, F x ∂cubes (Fin (n+1))) = ∫ y, ∫ z, F (put z y) ∂die ∂cubes (Fin n) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => die) 0).symm
  unfold cubes
  rw [← e.integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk]
  exact integral_prod_symm _ ((h.compose mput).integrable _)

def lower (F : X (n+1) → ℝ) (y : X n) := rms (fun t => F (put t y))

lemma nice_lower {F : X (n+1) → ℝ} (h : Nice F) : Nice (lower F) := by
  constructor
  · exact (h.squared.compose mput).meas.stronglyMeasurable.integral_prod_left'
      (μ := die) |>.measurable.sqrt
  · exact fun _ => Real.sqrt_nonneg _
  · intro y
    apply Real.sqrt_le_one.mpr
    exact (h.squared.compose (mput.comp (measurable_prodMk_right (y:=y)))).bounded die

lemma square_lower {F : X (n+1) → ℝ} (h : Nice F) :
    (∫ y, (lower F y)^2 ∂cubes (Fin n)) = ∫ x, F x ^ 2 ∂cubes (Fin (n+1)) := by
  rw [decompose h.squared]
  apply congrArg (fun f : X n → ℝ => ∫ y, f y ∂cubes (Fin n))
  funext y
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

def Local (g : Network E V) (F : V → (E → ℝ) → ℝ) :=
  ∀ i (x y : E → ℝ), (∀ e, g.inc e i → x e = y e) → F i x = F i y

def Network.pull (g : Network E V) {A : Type} (f : A → E) : Network A V :=
  ⟨fun a => g.l (f a),fun a => g.r (f a),fun _ => g.different _⟩

lemma local_lower (g : Network (Fin (n+1)) V) {F : V → X (n+1) → ℝ}
    (h : Local g F) : Local (g.pull Fin.succ) (fun i => lower (F i)) := by
  intro i x y he
  apply congrArg rms
  funext t
  apply h
  intro j
  cases j using Fin.cases
  · simp
  · intro hj; simp only [put_rest]; exact he _ hj

variable [Fintype V]

theorem by_dice {n : ℕ} (g : Network (Fin n) V) (F : V → X n → ℝ)
    (h : ∀ i, Nice (F i)) (loc : Local g F) :
    (∫ x, ∏ i, F i x ∂cubes (Fin n)) ≤
       ∏ i, Real.sqrt (∫ x, (F i x)^2 ∂cubes (Fin n)) := by
  induction n with
  | zero =>
    let x : X 0 := fun _ => 0
    have p (i : V) : F i = fun _ => F i x :=
      funext fun y => congrArg _ (Subsingleton.elim y x)
    have a (i : V) (y : X 0) : F i y = F i x :=
      congrArg _ (Subsingleton.elim y x)
    have b (i : V) : (∫ y, (F i y)^2 ∂cubes (Fin 0))=(F i x)^2 := by
      rw [p i]; simp
    have t : (fun y => ∏ i, F i y) = (fun _ : X 0 => ∏ i, F i x) :=
      funext fun y => Finset.prod_congr rfl fun i _ => a i y
    simp_rw [b,Real.sqrt_sq ((h _).lo _)]
    rw [t]; simp
  | succ n ih =>
    let G (i : V) := lower (F i)
    have hG (i) : Nice (G i) := nice_lower (h i)
    have p (x : X n) : (∫ t, ∏ i, F i (put t x) ∂die) ≤ ∏ i, G i x := by
      apply peel (fun i t => F i (put t x))
        (fun i => (h i).compose (mput.comp (measurable_prodMk_right (y:=x))))
        (g.l 0) (g.r 0) (g.different 0)
      intro i a b t s
      apply loc
      intro j
      cases j using Fin.cases
      · intro e; exact (e.elim (fun u => a u.symm) (fun u => b u.symm)).elim
      · simp
    have h₁ := Nice.product h
    have h₂ : Nice (fun x : X n => ∫ t, ∏ i, F i (put t x) ∂die) := by
      constructor
      · exact (h₁.compose mput).meas.stronglyMeasurable.integral_prod_left'
          (μ := die) |>.measurable
      · exact fun x => integral_nonneg fun t => h₁.lo _
      · exact fun x => (h₁.compose (mput.comp (measurable_prodMk_right (y:=x)))).bounded die
    rw [decompose h₁]
    refine (integral_mono (h₂.integrable _) ((Nice.product hG).integrable _) p).trans ?_
    have k := ih (g.pull Fin.succ) G hG (local_lower _ loc)
    simpa only [G,square_lower (h _)] using k

theorem read_twice [Fintype E] (g : Network E V) (F : V → (E → ℝ) → ℝ)
    (h : ∀ i, Nice (F i)) (loc : Local g F) :
    (∫ x, ∏ i, F i x ∂cubes E) ≤
       ∏ i, Real.sqrt (∫ x, (F i x)^2 ∂cubes E) := by
  let e := Fintype.equivFin E
  let T := MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
  have mp : MeasurePreserving T (cubes (Fin (Fintype.card E))) (cubes E) :=
    measurePreserving_arrowCongr' (fun _ => die) (fun _ => die) e.symm
      (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)
  let G (i : V) (x : X (Fintype.card E)) := F i (T x)
  have lg : Local (g.pull e.symm) G := by
    intro i x y k
    apply loc
    intro a ha
    change x (e a) = y (e a)
    apply k
    change g.inc (e.symm (e a)) i
    rwa [e.symm_apply_apply]
  have b := by_dice _ G (fun i => (h i).compose T.measurable) lg
  rw [←mp.integral_comp' (fun x => ∏ i, F i x)]
  have sq (i : V) : (∫ x, (F i x)^2 ∂cubes E) =
      ∫ y, (G i y)^2 ∂cubes (Fin (Fintype.card E)) :=
    (mp.integral_comp' (fun x => (F i x)^2)).symm
  simp_rw [sq]
  exact b

theorem joint [Fintype E] {g : Network E V} {s : V → Set (E → ℝ)}
    (h : Legal g s) :
    ((cubes E).real (allH s))^2 ≤ ∏ i, (cubes E).real (s i) := by
  let F (i : V) := (s i).indicator (1 : (E → ℝ) → ℝ)
  have hn (i) : Nice (F i) := by
    refine ⟨measurable_one.indicator (h.1 i),?_,?_⟩
    · intro x; by_cases m : x ∈ s i <;> simp [F,m]
    · intro x; by_cases m : x ∈ s i <;> simp [F,m]
  have he : Local g F := by
    intro i x y k
    by_cases m : x ∈ s i
    · simp [F,m,(h.2 i x y k).mp m]
    · simp [F,m,mt (h.2 i x y k).mpr m]
  have hu : MeasurableSet (allH s) := by
    have w : allH s = ⋂ i, s i := by ext; simp [allH]
    rw [w]; exact MeasurableSet.iInter h.1
  have prod : (fun x => ∏ i, F i x) = (allH s).indicator (1 : (E → ℝ) → ℝ) := by
    funext x
    by_cases t : ∀ i, x ∈ s i
    · simp [F,t,allH]
    · have w := not_forall.mp t
      obtain ⟨i,k⟩ := w
      have z : x ∉ allH s := t
      rw [indicator_of_notMem z]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem k _)
  have power (i) : (∫ x, (F i x)^2 ∂cubes E) = (cubes E).real (s i) := by
    have t : (fun x => (F i x)^2) = F i := by
      funext x; by_cases m : x ∈ s i <;> simp [F,m]
    rw [t]; exact integral_indicator_one (h.1 i)
  have e := read_twice g F hn he
  rw [prod,integral_indicator_one hu] at e
  simp_rw [power] at e
  have z := pow_le_pow_left₀ measureReal_nonneg e 2
  rw [←Finset.prod_pow] at z
  simpa only [Real.sq_sqrt measureReal_nonneg] using z

end
#print axioms decompose
#print axioms local_lower
#print axioms by_dice
#print axioms read_twice
#print axioms joint
end Dicey
