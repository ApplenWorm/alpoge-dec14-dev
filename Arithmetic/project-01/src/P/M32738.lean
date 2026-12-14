module
public import P.M56476

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.Core (w647678)

variable {p : ℕ} {m : ℕ}

section w652623

private lemma w787324 {ι S : Type} [CommRing S] (w : ℕ) :
    w652623 p m w (0 : v129527 S fun _ : ι => m + 1) := by
  intro a ha; simp at ha

private lemma w065263 {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : v129527 S fun _ : ι => m + 1} (hP : w652623 p m w P) : w652623 p m w' P :=
  fun a ha => h.trans (hP a ha)

private lemma w334754 {ι S : Type} [CommRing S] {w : ℕ} {P Q : v129527 S fun _ : ι => m + 1}
    (hP : w652623 p m w P) (hQ : w652623 p m w Q) : w652623 p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma w634636 {ι S : Type} [CommRing S] {w : ℕ} {P : v129527 S fun _ : ι => m + 1}
    (hP : w652623 p m w P) : w652623 p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha

private lemma w385983 {ι S : Type} [CommRing S] {w : ℕ} {P Q : v129527 S fun _ : ι => m + 1}
    (hP : w652623 p m w P) (hQ : w652623 p m w Q) : w652623 p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact w334754 hP (w634636 hQ)

private lemma w434213 {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : v129527 S fun _ : ι => m + 1}
    (hP : w652623 p m w P) (hQ : w652623 p m w' Q) : w652623 p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma w203007 {ι S : Type} [CommRing S] {w : ℕ} (P : v129527 S fun _ : ι => m + 1)
    {Q : v129527 S fun _ : ι => m + 1} (hQ : w652623 p m w Q) : w652623 p m w (P * Q) := by
  simpa using w434213 (w := 0) (fun a _ => Nat.zero_le _) hQ

private lemma w952990 {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → v129527 S fun _ : ι => m + 1) (h : ∀ k ∈ s, w652623 p m w (f k)) :
    w652623 p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (w652623 p m w) (fun _ _ => w334754) (w787324 w) h

private lemma w642254 {ι S : Type} [CommRing S] {w : ℕ} {P : v129527 S fun _ : ι => m + 1}
    (hP : w652623 p m w P) (k : ℕ) : w652623 p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w434213 ih hP

private lemma w191362 {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → v129527 S fun _ : ι => m + 1) (h : ∀ k ∈ s, w652623 p m (w k) (f k)) :
    w652623 p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact w434213 (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

private lemma v551194 {ι : Type} (a : v973332 (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => w724118 p m v.1.2) a =
      ∑ v ∈ a.support, a v * w724118 p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl

private lemma w576096 [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < w724118 p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)

private lemma w516862 {ι S : Type} [CommRing S] (v : v973332 fun _ : ι => m + 1) :
    w652623 p m (w724118 p m v.1.2) (X v : v129527 S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [v551194]

private lemma w624812 [Fact p.Prime] {ι S : Type} [CommRing S] {P : v129527 S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : w652623 p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, w573381⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr w573381
  rw [v551194]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * w724118 p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero w573381 (w576096 v.2).ne')

private lemma w042836 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : v973332 fun _ : ι => m + 1) : w652623 p m (w724118 p m v.1.2) (v957874 p m J (X v)) := by
  rw [v957874, aeval_X]
  exact w952990 _ _ fun k _ => w203007 _ (w516862 (S := S) ⟨(k, v.1.2), v.2⟩)

private lemma w446234 {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* v129527 S fun _ : ι => m + 1) (g : v973332 (fun _ : κ₁ => m + 1) → v129527 S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, w652623 p m (w724118 p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : v129527 A fun _ : κ₁ => m + 1} (hP : w652623 p m w P) : w652623 p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine w952990 _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine w203007 _ ?_
  have w959680 := hP d hd
  have w579870 : d ≠ 0 := by rintro rfl; simp at w959680; omega
  obtain ⟨v0, w961853⟩ := Finsupp.support_nonempty_iff.mpr w579870
  rw [Finsupp.prod]
  refine w065263 ?_ (w191362 d.support (fun v => d v * (w724118 p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => w642254 (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp w961853)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) w961853)
  rw [v551194] at w959680
  simp only [mul_add, Finset.sum_add_distrib]
  omega

end w652623

section Witt
variable [Fact p.Prime]

private lemma w523654 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)

private lemma w547138 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this

private lemma w758111 {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply w547138
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    w523654 fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]

omit [Fact p.Prime] in
private lemma w995281 {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (w317477 p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [w317477, WittVector.coeff_mk, show j ≤ m by omega]

private lemma w778340 {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl

end Witt

section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

omit [Fact p.Prime] in
private lemma w127356 {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : v129527 S fun _ : ι => m + 1} (h : w652623 p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega

private lemma w165493 (w169090 : w573378) {κ : Type} (s : ℕ)
    (a b : WittVector p (v129527 Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, w652623 p m (w724118 p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, w652623 p m (w724118 p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    w652623 p m (w724118 p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := w169090 p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* v129527 Ω fun _ : Fin 2 => m + 1)
      ((0 : w300491 p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * w317477 p (fun _ : Fin 2 => m + 1) Ω k) =
      w317477 p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : w652623 p m (w724118 p m j + 1)
      ((eval₂ (WittVector.map C) (w317477 p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : w300491 p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        v957874 p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : w300491 p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : w652623 p m (w724118 p m j + 1)
      ((w317477 p (fun _ : Fin 2 => m + 1) Ω 0 + w317477 p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : w300491 p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [v957874]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : v973332 (fun _ : Fin 2 => m + 1) → v129527 Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, w652623 p m (w724118 p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := w446234 C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (v129527 Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (w317477 p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply w523654
    intro i hi
    rw [WittVector.map_coeff, w995281 k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((w317477 p (fun _ : Fin 2 => m + 1) Ω 0 +
      w317477 p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply w547138
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring

omit [CharP Ω p] in
private lemma w376243 {ι κ : Type} (x : w300491 p ι Ω)
    (x' : w300491 p ι (v129527 Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [w778340, w778340, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]

omit [CharP Ω p] in
private lemma w370581 {ι κ : Type} [Fintype κ] {x : w300491 p ι Ω} {J : ι → κ → Ω}
    {x' : w300491 p ι (v129527 Ω fun _ : κ => m + 1)} (h : v849713 p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : w652623 p m (w724118 p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - v957874 p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := w127356 (by omega) h0
  have e1 := w127356 (w576096 (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (w042836 (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0

private lemma v151862 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v w573381
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun w573381 i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this

end Newton

section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

private lemma w939355 (w169090 : w573378) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : w300491 p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, w647678 (m + 1) (eval x (ρ i)) 0)
    (w513829 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : w300491 p ι (v129527 Ω fun _ : κ => m + 1), v849713 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      w652623 p m (w724118 p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := w169090 p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : w652623 p m (w724118 p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        v957874 p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have w745081 : v957874 p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [v957874]
    refine (aeval_X _ _).trans ?_
    simp [w513829 i hi, zero_pow hp0]
  rw [w745081, sub_zero, w758111] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]

private lemma w481967 (w169090 : w573378) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : w300491 p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (w463283 : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : w300491 p ι (v129527 Ω fun _ : κ => m + 1)) (hx' : v849713 p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      w652623 p m (w724118 p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : w300491 p ι (v129527 Ω fun _ : κ => m + 1), v849713 p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      w652623 p m (w724118 p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (v129527 Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with w730890
  have w745764 : ∀ i ∉ T, ∀ j ≤ m, w652623 p m (w724118 p m j + s) ((E i).coeff j) := hE
  set c : v973332 (fun _ : ι => m + 1) → v129527 Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have w970366 : ∀ v, w652623 p m (w724118 p m v.1.2 + s) (c v) := by
    intro v
    have w573381 : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact w787324 _
    · exact w634636 (w745764 _ h _ (by omega))
  have w179122 : ∀ k j (hj1 : j < m + 1), w652623 p m (w724118 p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => w970366 _
  set σ : (v129527 (v129527 Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* v129527 Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have w492202 : ∀ {w : ℕ} (_ : 0 < w) {P : v129527 (v129527 Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      w652623 p m w P → w652623 p m (w + s) (σ P) :=
    fun hw _ hP => w446234 (RingHom.id _) c s w970366 hw hP
  have w994122 : ∀ y : WittVector p (v129527 Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have w798489 : ∀ (K : ι → ι → v129527 Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (v957874 p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [v957874]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → v129527 Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set w101655 : ι → MvPolynomial ι (WittVector p (v129527 Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with w887066
  obtain ⟨h3, hY⟩ := w169090 p m (v129527 Ω fun _ : κ => m + 1) ι ι x' J'
  set w862646 : w300491 p ι (v129527 (v129527 Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      w317477 p (fun _ : ι => m + 1) (v129527 Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → v129527 Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (w101655 i))).coeff 0 * J' l k with hG
  have hY' : v849713 p m (fun i => eval x' (w101655 i)) G
      (fun i => eval₂ (WittVector.map C) w862646 (w101655 i)) := hY w862646 h3 ι w101655
  have hx0 := w370581 hx'
  refine ⟨fun l => WittVector.map σ (w862646 l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        w652623 p m (w724118 p m j + s) ((WittVector.map σ (w862646 l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : w652623 p m (w724118 p m j + 1)
          ((w862646 l - WittVector.map C (x' l)).coeff j - v957874 p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (w862646 l) - x' l).coeff j =
          σ ((w862646 l - WittVector.map C (x' l)).coeff j - v957874 p m J' (X ⟨(l, j), hj1⟩)) +
            σ (v957874 p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, w994122]
      rw [e1, w798489]
      refine w334754 (w065263 (by omega) (w492202 (by omega) h)) ?_
      exact w952990 _ _ fun k _ => w203007 _ (w179122 _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have w574162 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change w652623 p m (w724118 p m j + 1)
      ((WittVector.map σ (w862646 l) - WittVector.map C (x l)).coeff j -
        v957874 p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, w652623 p m (w724118 p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : w652623 p m (w724118 p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - v957874 p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : w652623 p m (w724118 p m j) (v957874 p m J (X ⟨(l, j), hj2⟩)) := w042836 J _
      simpa using w334754 (w065263 (by omega) h) h'
    have hsum := w165493 w169090 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (w862646 l) - x' l) ha (fun j hj => w065263 (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (w862646 l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (w862646 l) - x' l) := by ring
    have h : w652623 p m (w724118 p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - v957874 p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have w694113 : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (w862646 l) - x' l)).coeff j -
        v957874 p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (w862646 l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (w862646 l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - v957874 p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (w862646 l) - x' l).coeff j := by ring
    rw [w694113]
    exact w334754 (w334754 (by simpa using hsum) h) (w065263 (by omega) (hδ l j hj))
  ·
    intro i hi
    have w633072 : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* v129527 Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have w107972 : eval₂ (WittVector.map C) (fun l => WittVector.map σ (w862646 l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) w862646 (w101655 i)) := by
      rw [eval₂_comp_left, w887066]
      simp only
      rw [eval₂_map, w633072]
      rfl
    set Y := eval₂ (WittVector.map C) w862646 (w101655 i) with w850221
    have w952469 : eval x' (w101655 i) = E i := by simp only [w887066, w730890]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (w101655 i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [w887066]
        rw [pderiv_map]
        exact w376243 x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, w463283 _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), w652623 p m (w724118 p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : w652623 p m (w724118 p m j + 1)
          ((Y - WittVector.map C (eval x' (w101655 i))).coeff j - v957874 p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [w952469] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - v957874 p m G (X ⟨(i, j), hj1⟩)) +
            σ (v957874 p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, w994122]
      have w391614 : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have w623877 : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases w602379 : k ∈ T
          · simp [w602379, hc]
          · simp [w602379, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have w522194 : w652623 p m (w724118 p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine w952990 _ _ fun k _ => ?_
        have hn : w652623 p m 1 (G i k - C (constantCoeff (G i k))) := w624812 (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have w462571 : w652623 p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact w203007 _ hn
        exact w065263 (by omega) (w434213 w462571 (w179122 k j hj1))
      have w694113 : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← w623877, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [w391614, add_mul]
      rw [e1, w798489, w694113]
      have hQ := w065263
        (show w724118 p m j + (s + 1) ≤ w724118 p m j + 1 + s by omega) (w492202 (by omega) h)
      convert w334754 hQ w522194 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have w143579 : ∀ j ≤ m, w652623 p m (w724118 p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := w385983 (w065263 (by omega) (hd j (by omega))) (w745764 i hi j hj)
      simpa using this
    have w120650 := w165493 w169090 s (E i) (WittVector.map σ Y - E i) (w745764 i hi) w143579 j hj
    rw [w107972]
    have w574061 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [w574061]
    convert w334754 (w065263 (by omega) w120650) (hd j hj1) using 1
    ring

end Step

theorem w940599 : w184760 := by
  intro w169090 p _ m t Ω ι κ _ _ _ _ T ρ x J hz w553300 w513829
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, w778340, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, w463283, hM⟩ := v151862 T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v w674706 w573381 => w553300.2 v w674706 fun i hi => by simpa only [hD] using w573381 i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : w300491 p ι (v129527 Ω fun _ : κ => m + 1), v849713 p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, w652623 p m (w724118 p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact w939355 w169090 T ρ x J hz w513829
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact w481967 w169090 T ρ x J M w463283 hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => w065263 (by omega) (h2 i hi j hj)⟩

end w439130.V.v817492
