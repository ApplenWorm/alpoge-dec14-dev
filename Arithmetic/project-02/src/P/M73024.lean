module
public import P.M56476

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.v542217 (w007973)


variable {p : ℕ} {m : ℕ}

private lemma w576096 [Fact p.Prime] {σ : Type} (v : v973332 fun _ : σ => m + 1) :
    0 < w724118 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma w065263 {σ S : Type} [CommRing S] {a b : ℕ} {P : v129527 S fun _ : σ => m + 1}
    (h : w652623 p m a P) (hb : b ≤ a) : w652623 p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma w334754 {σ S : Type} [CommRing S] {a : ℕ} {P R : v129527 S fun _ : σ => m + 1}
    (hP : w652623 p m a P) (hR : w652623 p m a R) : w652623 p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma w952990 {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → v129527 S fun _ : σ => m + 1) (h : ∀ i ∈ s, w652623 p m a (P i)) :
    w652623 p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact w334754 (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma w434213 {σ S : Type} [CommRing S] {a b : ℕ} {P R : v129527 S fun _ : σ => m + 1}
    (hP : w652623 p m a P) (hR : w652623 p m b R) : w652623 p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma w467051 {σ S : Type} [CommRing S] (d : v174850 fun _ : σ => m + 1) (r : S) :
    w652623 p m (Finsupp.weight (fun v => w724118 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma w129491 {σ S : Type} [CommRing S] {w : ℕ} {P : v129527 S fun _ : σ => m + 1}
    (h : w652623 p m (w + 1) P) : v804236 p m w P = 0 := by
  ext d
  simp only [v804236, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma w664738 [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : v129527 S fun _ : σ => m + 1} (h : constantCoeff P = 0) : w652623 p m 1 P := by
  classical
  intro d hd
  have w579870 : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, w573381⟩ := Finsupp.ne_iff.1 w579870
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 w573381
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • w724118 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero w573381 (w576096 v).ne')

private lemma w127356 {σ S : Type} [CommRing S] {P : v129527 S fun _ : σ => m + 1}
    (h : w652623 p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma w937465 {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (v973332 fun _ : σ => m + 1) → v973332 fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : v129527 S fun _ : σ => m + 1} (h : w652623 p m a P) : w652623 p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine w952990 _ _ fun d hd => ?_
  rw [rename_monomial]
  refine w065263 (w467051 _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma w769093 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : v973332 fun _ : ι => m + 1) :
    v957874 p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : v973332 fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma w725199 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    v957874 p m J (C a : v129527 S fun _ : ι => m + 1) = C a := by
  unfold v957874
  rw [aeval_C, algebraMap_eq]

private lemma w510465 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : v973332 fun _ : ι => m + 1) :
    v957874 p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : v973332 fun _ : κ => m + 1)) := by
  rw [map_mul, w725199, w769093, Finset.mul_sum]
  rfl

private lemma w678866 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : v129527 S fun _ : ι => m + 1) :
    (v957874 p m A P).map f = v957874 p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [w725199, MvPolynomial.map_C, MvPolynomial.map_C, w725199]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (w769093 A v)).trans ?_).trans
      (congrArg (v957874 p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [w769093, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma w168307 [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : v129527 S fun _ : ι => m + 1) :
    v957874 p m B (v957874 p m A P) = v957874 p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, w769093, w769093, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    w510465 B _ (⟨(k, v.1.2), v.2⟩ : v973332 fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def w987556 {σ τ : Type} (v : v973332 fun _ : τ => m + 1) : v973332 fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def w270753 {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma w446474 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (w169090 : w573378) {x : w300491 p ι S} {A B : ι → κ → S}
    {y y' : w300491 p ι (v129527 S fun _ : κ => m + 1)} (hy : v849713 p m x A y) (hy' : v849713 p m 0 B y') :
    v849713 p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : v849713 p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : v957874 p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : v973332 fun _ : ι ⊕ ι => m + 1)) =
          v957874 p m A (X (⟨(l, j), h⟩ : v973332 fun _ : ι => m + 1)) :=
        (w769093 _ _).trans (w769093 A ⟨(l, j), h⟩).symm
      change w652623 _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : v957874 p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : v973332 fun _ : ι ⊕ ι => m + 1)) =
          v957874 p m B (X (⟨(l, j), h⟩ : v973332 fun _ : ι => m + 1)) :=
        (w769093 _ _).trans (w769093 B ⟨(l, j), h⟩).symm
      change w652623 _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (w169090 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma w819921 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (w169090 : w573378) (x : w300491 p ι S) :
    v849713 p m x (fun _ _ => (0 : S)) (w300491.map C x : w300491 p ι (v129527 S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (w169090 p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [w300491.map]

private lemma w562453 [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (w169090 : w573378) :
    v849713 p m (0 : w300491 p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => w317477 p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (w169090 p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def w852933 (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (v129527 Ω fun _ : κ => m + 1) →ₐ[K] v129527 Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (w987556 (σ := ι) (m := m))).restrictScalars K

private lemma w897124 [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : w300491 p ι Ω} {J : ι → κ → Ω}
    {x' : w300491 p ι (v129527 Ω fun _ : κ => m + 1)}
    (h : v849713 p m x J x') :
    v849713 p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (w300491.map ((w852933 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (v129527 Ω fun _ : κ => m + 1) →+* v129527 Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (w852933 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have w249483 : ∀ w : v973332 fun _ : κ => m + 1, φ (X w) = X (w987556 w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (v129527 Ω fun _ : κ => m + 1) →+* v129527 Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (v129527 Ω fun _ : κ => m + 1) →+* v129527 Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : v957874 p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (v957874 p m J (X v)) := by
    refine (w769093 _ _).trans (Eq.trans ?_ (congrArg φ (w769093 J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : v973332 fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (w249483 _))).symm
  change w652623 p m _ ((WittVector.map (φ : (v129527 Ω fun _ : κ => m + 1) →+* v129527 Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    v957874 p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact w937465 (w987556 (σ := ι)) (fun _ => rfl) (h v)

private lemma w538340 [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : w300491 p ι Ω} {J : ι → κ → Ω} {x' : w300491 p ι (v129527 Ω fun _ : κ => m + 1)}
    (h : v849713 p m x J x') (g : w007973 K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (v129527 Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (v129527 Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have w744408 : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (w968919 φ x' g).trans
    (congrArg (fun e : w007973 K (m + 1) ι →ₐ[K] Ω => e g) (w480998 fun l => ?_))
  have hz : ∀ v : v973332 fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := w127356 (w065263 (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [w769093, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (w744408 _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [w300491.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma w195429 {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : w007973 K (m + 1) ι) :
    ev K _ (fun l => w317477 p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : v973332 fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : v973332 fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, w695311]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : v973332 fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : v973332 fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma w850502 [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : w300491 p ι Ω) (g : w007973 K (m + 1) ι) :
    ev K _ (w300491.map (C : Ω →+* v129527 Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (w968919 (IsScalarTower.toAlgHom K Ω (v129527 Ω fun _ : σ => m + 1)) x g).symm

private lemma w307439 [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : w300491 p ι Ω) (Q : w007973 K (m + 1) ι) (I : v174850 fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : v174850 fun _ : ι => m + 1,
      ev K _ (w317477 p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (w195429 (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [v393700 _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [w850502, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [w258541, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma w107615 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : v174850 fun _ : ι => m + 1) :
    w652623 p m (Finsupp.weight (fun v => w724118 p m v.1.2) I)
      (ev K _ (fun l => w317477 p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [w195429, MvPolynomial.map_monomial, map_one]
  exact w937465 (p := p) (S := Ω)
    (fun v : v973332 fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : v973332 fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (w467051 (p := p) I (1 : Ω))

private lemma w994599 [Fact p.Prime] (w169090 : w573378) (w862040 : w684324) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : w007973 K (m + 1) ι) (x : w300491 p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : w652623 p m w (shift p m x Q)) (hS : w605237 p m K x J) :
    v957874 p m (w270753 J) (v804236 p m w (shift p m x Q)) =
      v957874 p m (w270753 (0 : ι → κ → Ω)) (v804236 p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', w745081, w721173⟩ := hS (w + 1)
  let η : w300491 p ι (v129527 Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => w317477 p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (w852933 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : w300491 p ι (v129527 Ω fun _ : ι ⊕ κ => m + 1) :=
    w300491.map (φ : (v129527 Ω fun _ : κ => m + 1) →+* v129527 Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := w562453 (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) w169090
  have h1 : v849713 p m x (w270753 J) (xs + η) := by
    have w513829 : w270753 J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [w270753]
    rw [w513829]
    exact w446474 w169090 (w897124 K w745081) hη
  have h0 : v849713 p m x (w270753 0) (w300491.map C x + η) := by
    have w513829 : w270753 (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [w270753]
    rw [w513829]
    exact w446474 w169090 (w819921 (κ := ι ⊕ κ) w169090 x) hη
  rw [← (w862040 p m K Ω ι (ι ⊕ κ) Q x (w270753 J) (xs + η) w hA h1).2,
    ← (w862040 p m K Ω ι (ι ⊕ κ) Q x (w270753 0) (w300491.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : v129527 Ω fun _ : ι ⊕ κ => m + 1,
      v804236 p m w a - v804236 p m w b = v804236 p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine w129491 ?_
  rw [v393700 xs η Q (Finset.Subset.refl _), v393700 (w300491.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine w952990 _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := w107615 (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : w007973 K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) := fun g => (w968919 φ x' g).symm
  rw [hxs, w850502]
  by_cases hI : Finsupp.weight (fun v => w724118 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← w307439]
      by_contra w713276
      have := hA I (MvPolynomial.mem_support_iff.2 w713276)
      omega
    rw [hc, map_zero, sub_zero]
    exact w065263 (w434213 (w937465 (w987556 (σ := ι)) (fun _ => rfl) (w721173 _ hc)) hM)
      (by omega)
  · have w860464 : w652623 p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine w664738 ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, w538340 w745081, sub_self]
    exact w065263 (w434213 w860464 hM) (by omega)

public theorem w426085 : w415990 := by
  intro w169090 w862040 p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := w994599 w169090 w862040 Q x J w hA hS
  set P := v804236 p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      v957874 p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        v957874 p m (Sum.elim ν b) ((v957874 p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [w678866, w168307]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (w270753 J l c) * Sum.elim ν b c a := by
    funext l a
    simp [w270753, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (w270753 (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [w270753, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc v957874 p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = v957874 p m (Sum.elim ν b) ((v957874 p m (w270753 J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = v957874 p m (Sum.elim ν b) ((v957874 p m (w270753 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = v957874 p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end w439130.V.v817492
