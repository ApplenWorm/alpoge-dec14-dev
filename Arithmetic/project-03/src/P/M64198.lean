module
public import P.M56476

@[expose] public section

noncomputable section
namespace w439130.V.v817492.w923257
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606 w439130.w966260.w738162 w439130.V.w618655
open w439130.w966260.v542217 (w007973 w092630)
open w439130.w966260.Core (w647678)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def w756605 (p m : ℕ) {κ : Type} (a : v174850 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : v973332 fun _ : κ => m + 1 => w724118 p m v.1.2) a

def w670968 (p m : ℕ) {μ ν : Type} (a : v174850 fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : v973332 fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a

def w552253 (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (v129527 Ω fun _ : μ ⊕ ν => m + 1) where
  carrier := {P | ∀ a ∈ P.support, d ≤ w670968 p m a ∨ t ≤ w756605 p m a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    rcases hP a' ha' with h | h
    · left
      exact h.trans (by unfold w670968; rw [map_add]; exact Nat.le_add_left _ _)
    · right
      exact h.trans (by unfold w756605; rw [map_add]; exact Nat.le_add_left _ _)

def w873292 (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (v129527 S fun _ : κ => m + 1) where
  carrier := {P | w652623 p m t P}
  zero_mem' := by simp [w652623]
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _)

def w830959 {μ ν : Type} (v : v973332 fun _ : μ => m + 1) : v973332 fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩

def w829913 (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (v129527 Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (v129527 Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)

def w338984 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))


omit [Fact p.Prime] in
theorem w464926 {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : v129527 Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ w552253 p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ w670968 p m a ∨ t ≤ w756605 p m a :=
  Iff.rfl

omit [Fact p.Prime] in
theorem w667806 {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : v129527 Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ w552253 p m μ ν Ω t d) (hP' : P' ∈ w552253 p m μ ν Ω t e) :
    P * P' ∈ w552253 p m μ ν Ω t (d + e) := by
  classical
  rw [w464926] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : w670968 p m (b + c) = w670968 p m b + w670968 p m c := by
    simp only [w670968, map_add]
  have hl : w756605 p m (b + c) = w756605 p m b + w756605 p m c := by
    simp only [w756605, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)

omit [Fact p.Prime] in
theorem w630656 {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : v129527 Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ w552253 p m μ ν Ω t 0 :=
  w464926.mpr fun _ _ => Or.inl (Nat.zero_le _)

omit [Fact p.Prime] in
theorem w741572 {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    w552253 p m μ ν Ω t d ≤ w552253 p m μ ν Ω t d' := by
  intro P hP
  rw [w464926] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1

omit [Fact p.Prime] in
theorem w813024 {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : v174850 fun _ : μ ⊕ ν => m + 1) : w670968 p m a = ∑ k, w731930 p a (.inr k) := by
  simp only [w670968, w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp

omit [Fact p.Prime] in
theorem w133353 {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : v129527 Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ w552253 p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ w552253 p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using w630656 (p := p) (t := t) (1 : v129527 Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact w667806 ih h

omit [Fact p.Prime] in
theorem w253787 {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (v973332 fun _ : ν' => m + 1) → v129527 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ w552253 p m μ ν Ω t (p ^ u.1.2)) (a : v174850 fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ w552253 p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using w630656 (p := p) (t := t) (1 : v129527 Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact w667806 (w133353 (hg u) _) ih

theorem w796207 {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (v973332 fun _ : ν' => m + 1) → v129527 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ w552253 p m μ ν Ω t (p ^ u.1.2))
    {P : v129527 K fun _ : ν' => m + 1} (hP : P ∈ w360719 p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ w552253 p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold w360719 at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (w741572 ?_ (w253787 g hg a))
  have w795580 : (θ : ℝ) ≤ v957260 p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : v957260 p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, w269440, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right w795580 (by positivity)
  exact_mod_cast h2


theorem w920934 {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

theorem w054114 {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this

theorem w014241 {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : w300491 p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem w038720 {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : w300491 p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((w092630 p K (w317477 p (fun _ : ι => m + 1) K) f).coeff j) =
      (w092630 p K x f).coeff j := by
  set φ := w357961.w560388.w846893.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have w428092 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (v129527 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((w092630 p K (w357961.w560388.w846893.w317477 p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (w092630 p K (w357961.w560388.w846893.w317477 p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [w439130.w966260.v542217.w092630, coe_eval₂Hom]
  rw [eval₂_comp_left, w428092]
  refine w014241 _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, w357961.w560388.w846893.w317477,
    WittVector.coeff_mk]
  split
  · rw [hφ, w357961.w560388.w846893.ev]
    exact MvPolynomial.aeval_X _ _
  · omega


omit [Fact p.Prime] in
theorem w061670 {μ ν : Type} : Function.Injective (w830959 (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [w830959, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

omit [Fact p.Prime] in
theorem w937465 {μ ν S : Type} [CommRing S] {t : ℕ} {P : v129527 S fun _ : μ => m + 1}
    (h : w652623 p m t P) : w652623 p m t (rename (w830959 (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective w061670, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, w830959] using this

theorem w897124 {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : w300491 p ι S)
    (J : ι → μ → S) (x₀ : w300491 p ι (v129527 S fun _ : μ => m + 1)) (h : v849713 p m x J x₀) :
    v849713 p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (w830959 (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have w573381 := w937465 (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* v129527 S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (w830959 (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert w573381 using 1
  rw [map_sub]
  congr 1
  simp only [v957874, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    add_zero, aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (w830959 (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : v973332 fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
theorem w769093 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : v973332 fun _ : ι => m + 1) :
    v957874 p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold v957874
  exact aeval_X _ _

theorem w446474 (w257914 : w573378) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : w300491 p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : w300491 p ι (v129527 S fun _ : κ => m + 1))
    (h₁ : v849713 p m x J₀ x₁) (h₂ : v849713 p m 0 J₁ y) : v849713 p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : v849713 p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [w769093] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [w769093] at this ⊢
      simpa using this
  have h := (w257914 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have w694113 : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, w694113] at h
  exact h

theorem w475401 {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : w300491 p ι Ω) (J : ι → κ → Ω) (x' : w300491 p ι (v129527 Ω fun _ : κ => m + 1)) (h : v849713 p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((w092630 p K x' f).coeff 0) = (w092630 p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        v957874 p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra w713276
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact w713276)
      simp at this
    have hs : ∀ a b : WittVector p (v129527 Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [w769093] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have w428092 : (WittVector.map (p := p) (constantCoeff : (v129527 Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (v129527 Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((w092630 p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (v129527 Ω fun _ : κ => m + 1) →+* Ω)
          (w092630 p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [w092630, coe_eval₂Hom]
        rw [eval₂_comp_left, w428092]
        rfl
    _ = (w092630 p K x f).coeff 0 := by
        simp only [w092630, coe_eval₂Hom]
        refine w014241 _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]

end w439130.V.v817492.w923257
