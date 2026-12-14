import P.M58304
import P.M36025

set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open w810138.w250134 MvPolynomial
open w299695 (w524132 w731930 Le)
variable {ι σ τ γ ν F A : Type} [Field F] [CommRing A]

abbrev w943200 (Y : ℕ) (f : MvPolynomial ι ℤ) : Prop := w418758 f Y (2 ^ Y)
def w269440 [Fintype ι] (z v : ι → A) (f : MvPolynomial ι ℤ) : A := ∑ l, v l * aeval z (pderiv l f)
def w040741 [Fintype ι] (Y : ℕ) (z : ι → F) : Submodule F (ι → F) where
  carrier := {v | ∀ f, w943200 Y f → aeval z f = 0 → w269440 z v f = 0}
  add_mem' a b f h e := by
    have := congrArg₂ (· + ·) (a f h e) (b f h e)
    simpa only [w269440, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using this
  zero_mem' f _ _ := by simp [w269440]
  smul_mem' c v a f h e := by
    have := congrArg (c * ·) (a f h e)
    simpa only [w269440, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_zero] using this
def w978905 [Fintype γ] [Fintype ν] (Y : ℕ) (κ : γ → F) (x : ν → F) : Submodule F (ν → F) := (w040741 Y (Sum.elim κ x)).comap
  (⟨⟨Sum.elim 0, fun _ _ => funext (Sum.rec (fun _ => (add_zero _).symm) fun _ => rfl)⟩,
    fun c _ => funext (Sum.rec (fun _ => (mul_zero c).symm) fun _ => rfl)⟩ : (ν → F) →ₗ[F] γ ⊕ ν → F)
theorem w920107 [Fintype γ] [Fintype ν] {Y : ℕ} {κ : γ → F} {x v : ν → F} :
    v ∈ w978905 Y κ x ↔ Sum.elim (0 : γ → F) v ∈ w040741 Y (Sum.elim κ x) := Iff.rfl
def Stab (X Z : ℕ) (z : ι → F) : Prop := ∀ (σ : Type) (I : σ → ι), Indep (z ∘ I) X → Indep (z ∘ I) Z
structure v568754 [Fintype ι] (X Y : ℕ) (z : ι → F) : Prop where
  w641148 : w524132 X
  card : Fintype.card ι ≤ X
  le : w731930 4 X ≤ Y
  w006465 : Stab X (w731930 40 Y) z

theorem w943200.mono {Y Y' : ℕ} {f : MvPolynomial ι ℤ} (h : w943200 Y f) (l : Y ≤ Y') : w943200 Y' f :=
  w418758.mono h l (pow_le_pow_right₀ one_le_two l)
theorem w100780 {D : ℕ} {B : ℝ} {f : MvPolynomial σ ℤ} (h : w418758 f D B) (e : σ → τ) : w418758 (rename e f) D B :=
  fun t ρ h1 h2 => by rw [aeval_rename]; exact h _ ρ h1 fun i => h2 _
theorem w802456 (i j : ι) : w943200 1 (X i - X j) := ((w418758.X i).v121055 (w418758.X j)).mono le_rfl (by norm_num)

section
variable [Fintype ι] {z v : ι → A} {Y Y' : ℕ}
theorem w396567 (a : ℤ) : w269440 z v (C a) = 0 := by simp only [w269440, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
theorem w724294 (i : ι) : w269440 z v (X i) = v i := by
  classical
  rw [w269440, Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp
theorem w493598 (f g : MvPolynomial ι ℤ) : w269440 z v (f + g) = w269440 z v f + w269440 z v g := by
  simp only [w269440, map_add, mul_add, Finset.sum_add_distrib]
theorem w434880 (f g : MvPolynomial ι ℤ) : w269440 z v (f - g) = w269440 z v f - w269440 z v g := by
  simp only [w269440, map_sub, mul_sub, Finset.sum_sub_distrib]
theorem w837436 (f g : MvPolynomial ι ℤ) : w269440 z v (f * g) = aeval z f * w269440 z v g + aeval z g * w269440 z v f := by
  simp only [w269440, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm]
theorem w271255 {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℤ) : w269440 z v (∑ a ∈ s, f a) = ∑ a ∈ s, w269440 z v (f a) := by
  simp only [w269440, map_sum, Finset.mul_sum]; exact Finset.sum_comm
theorem w548592 [Fintype τ] (G : τ → MvPolynomial ι ℤ) (f : MvPolynomial τ ℤ) :
    w269440 z v (aeval G f) = w269440 (fun j => aeval z (G j)) (fun j => w269440 z v (G j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, w396567]; exact w396567 a
  | add p q hp hq => rw [map_add, w493598, w493598, hp, hq]
  | mul_X p i hp => rw [map_mul, w837436, w837436, hp, aeval_X, aeval_X, w724294, comp_aeval_apply]
theorem w472298 [Fintype τ] (e : τ → ι) (f : MvPolynomial τ ℤ) : w269440 z v (rename e f) = w269440 (z ∘ e) (v ∘ e) f := by
  rw [rename_eq_aeval, w548592]
  simp only [Function.comp_def, aeval_X, w724294]
theorem w632286 {B : Type} [CommRing B] (φ : A →+* B) (f : MvPolynomial ι ℤ) : φ (aeval z f) = aeval (φ ∘ z) f ∧
    φ (w269440 z v f) = w269440 (φ ∘ z) (φ ∘ v) f := by
  have : ∀ f : MvPolynomial ι ℤ, φ (aeval z f) = aeval (φ ∘ z) f := comp_aeval_apply z φ.toIntAlgHom
  exact ⟨this f, by simp only [w269440, map_sum, map_mul, this, Function.comp_apply]⟩
theorem w633594 (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : aeval z (w269440 X 𝒟 f) = w269440 z (fun l => aeval z (𝒟 l)) f :=
  (w632286 (aeval z : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom f).2.trans (congrArg (w269440 · _ f) (funext (aeval_X z)))
theorem w559966 (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : w269440 X 𝒟 f = ∑ l, 𝒟 l * pderiv l f :=
  Finset.sum_congr rfl fun l _ => congrArg _ (by
    convert aeval_X_left_apply (pderiv l f) <;> exact Subsingleton.elim _ _)
variable {z v : ι → F}
theorem w829952 (l : Y ≤ Y') : w040741 Y' z ≤ w040741 Y z := fun _ h f s => h f (s.mono l)
theorem w506208 [Fintype τ] (h : v ∈ w040741 Y z) (e : τ → ι) : v ∘ e ∈ w040741 Y (z ∘ e) := fun f s h0 => by
  rw [← w472298]; exact h _ (w100780 s e) (by rwa [aeval_rename])
end
theorem w071595 {γ' ν' : Type} [Fintype γ] [Fintype ν] [Fintype γ'] [Fintype ν'] {Y Y' : ℕ} {κ : γ → F} {κ' : γ' → F}
    {x v : ν' → F} (h : v ∈ w978905 Y' κ' x) (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') (e : ν → ν') :
    v ∘ e ∈ w978905 Y κ (x ∘ e) := by
  choose b hb using fun i => hκ ⟨i, rfl⟩
  have := w506208 (w829952 l (w920107.1 h)) (Sum.map b e)
  rw [Sum.elim_comp_map, Sum.elim_comp_map, show κ' ∘ b = κ from funext hb] at this
  exact this

theorem w028654 {t : σ → F} {X Z : ℕ} (h : Indep t Z) (l : X ≤ Z) : Indep t X := fun f s => h f (w943200.mono s l)
theorem w913444 {t : σ → F} {X : ℕ} (h : Indep t X) {e : τ → σ} (he : Function.Injective e) : Indep (t ∘ e) X :=
  fun f s h0 => rename_injective e he ((h _ (w100780 s e) (by rwa [aeval_rename])).trans (map_zero _).symm)
theorem w077934 {t t' : σ → F} {X : ℕ} (h : Indep t X) (e : ∀ i, t' i = t i) : Indep t' X := funext e ▸ h
theorem w017588 {z : ι → F} {I : σ → ι} {X : ℕ} (h : Indep (z ∘ I) X) (l : 1 ≤ X) : Function.Injective I :=
  fun i j e => X_injective (sub_eq_zero.1 (h _ ((w802456 i j).mono l) (by simp [e])))
theorem Stab.comp {z : ι → F} {X Z : ℕ} (h : Stab X Z z) (e : τ → ι) : Stab X Z (z ∘ e) := fun σ I => h σ (e ∘ I)
theorem v568754.comp [Fintype ι] [Fintype τ] {z : ι → F} {X Y : ℕ} (h : v568754 X Y z) (e : τ → ι) (l : Fintype.card τ ≤ X) :
    v568754 X Y (z ∘ e) := ⟨h.w641148, l, h.le, h.w006465.comp e⟩
theorem v568754.mono [Fintype ι] {z : ι → F} {X Y Y' : ℕ} (h : v568754 X Y z) (l : w731930 4 X ≤ Y') (l' : Y' ≤ Y) : v568754 X Y' z :=
  ⟨h.w641148, h.card, l, fun σ I a => w028654 (h.w006465 σ I a) (w299695.w566885 40 l')⟩

theorem w775686 {z : ι → F} {X Z : ℕ} (l : 1 ≤ X)
    (h : ∀ s : Set ι, Indep (z ∘ (Subtype.val : s → ι)) X → Indep (z ∘ (Subtype.val : s → ι)) Z) : Stab X Z z := by
  intro σ I hI
  have inj := w017588 hI l
  have e : z ∘ (Subtype.val : Set.range I → ι) = (z ∘ I) ∘ (Equiv.ofInjective I inj).symm :=
    funext fun x => congrArg z (Equiv.apply_ofInjective_symm inj x).symm
  have := h (Set.range I) (by rw [e]; exact w913444 hI (Equiv.injective _))
  exact w077934 (w913444 this (Equiv.ofInjective I inj).injective) fun _ => rfl

theorem w006465 [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ w731930 (a * 2 ^ Fintype.card ι) P ∧ Stab X (w731930 a X) z := by
  classical
  by_contra hn
  obtain ⟨A, mem⟩ : ∃ A : ℕ → Finset (Set ι), ∀ n s, s ∈ A n ↔ Indep (z ∘ (Subtype.val : s → ι)) (w731930 (a * n) P) :=
    ⟨fun n => Finset.univ.filter fun s => Indep (z ∘ (Subtype.val : s → ι)) (w731930 (a * n) P), fun n s => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
  have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (A n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
    induction n with
    | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
    | succ n ih =>
      intro h
      have e : w731930 (a * (n + 1)) P = w731930 a (w731930 (a * n) P) := by rw [w299695.w506559, mul_add, mul_one, add_comm]
      have : (A (n + 1)).card < (A n).card := by
        refine Finset.card_lt_card ⟨fun s hs => (mem _ _).2 (w028654 ((mem _ _).1 hs) ((w299695.w765902 _ _).trans e.ge)),
          fun sub => hn ⟨_, w299695.w765902 (a * n) P, w299695.w249048 (Nat.mul_le_mul_left a (by omega)) P, ?_⟩⟩
        rw [← e]
        exact w775686 (hP.trans (w299695.w765902 _ _)) fun s hs => (mem _ _).1 (sub ((mem _ _).2 hs))
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

theorem v512875 [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : w524132 P) (l : Fintype.card ι ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ w731930 ((44 + a) * 2 ^ Fintype.card ι) P ∧ v568754 X (w731930 (4 + a) X) z := by
  obtain ⟨X, h1, h2, h3⟩ := w006465 z (44 + a) (le_trans (by norm_num) hP)
  exact ⟨X, h1, h2, hP.mono h1, l.trans h1, w299695.w249048 (Nat.le_add_right 4 a) X, by
    rwa [w299695.w506559, ← add_assoc]⟩

def w802353 (I : σ → ι) (j : ι) : Option σ → ι := fun o => o.elim j I
structure w151962 (X Z : ℕ) (z : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) : Prop where
  ind : Indep (z ∘ I) Z
  sz : ∀ j, w943200 X (P j)
  root : ∀ j, aeval (z ∘ w802353 I j) (P j) = 0
  sep : ∀ j, aeval (z ∘ w802353 I j) (pderiv none (P j)) ≠ 0
  free : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)

abbrev U (f : MvPolynomial (Option σ) ℤ) : Polynomial (MvPolynomial σ ℤ) := optionEquivLeft ℤ σ f
theorem w698297 (x : Option σ → F) (f : MvPolynomial (Option σ) ℤ) : aeval x f = (U f).eval₂ (w059768 (x ∘ some)) (x none) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [U, optionEquivLeft_C, Polynomial.eval₂_C, w576856, aeval_C, aeval_C]
  | add p q hp hq => rw [U, map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [U, map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem w236568 (f : MvPolynomial (Option σ) ℤ) : U (pderiv none f) = Polynomial.derivative (U f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [U, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [U, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Polynomial.derivative_mul] at hp ⊢
    rw [hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, mul_comm, add_comm]
theorem w839864 {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : w418758 f D B) (k : ℕ) : w418758 ((U f).coeff k) D B :=
  fun t ρ h1 h2 => by
    rw [← w576856, ← Polynomial.coeff_map]
    refine w463775 _ (fun V hV => ?_) k
    rw [Polynomial.eval_map]
    exact (congrArg norm (w698297 (fun o => o.elim V t) f)).symm.trans_le (h _ ρ h1 (Option.rec (hV.trans_le h1) h2))
theorem w575865 [Fintype σ] {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : w418758 f D B) : (U f).natDegree ≤ D :=
  ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree f none)).trans (w172155.v527400 _ f D B h).1

theorem v294300 [Fintype σ] [CharZero F] {x : Option σ → F} {X : ℕ} (h : Indep (x ∘ some) X) (hn : ¬ Indep x X) :
    ∃ P, w943200 (X + X * X) P ∧ aeval x P = 0 ∧ aeval x (pderiv none P) ≠ 0 := by
  classical
  simp only [Indep, not_forall] at hn
  obtain ⟨f, s, h0, w085608⟩ := hn
  have e : ∀ k, U ((pderiv none)^[k] f) = Polynomial.derivative^[k] (U f) ∧ w418758 ((pderiv none)^[k] f) X (2 ^ (X + k * X)) :=
    fun k => by
      induction k with
      | zero => exact ⟨rfl, by simpa using s⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w236568, ih.1]
        exact ⟨rfl, ((w172155.w042049 _ _ _ _ none).1 ih.2).mono le_rfl (le_of_eq (by ring))⟩
  have top : aeval x ((pderiv none)^[(U f).natDegree] f) ≠ 0 := by
    rw [w698297, (e _).1, Polynomial.eq_C_of_natDegree_le_zero ((Polynomial.natDegree_iterate_derivative _ _).trans_eq
      (Nat.sub_self _)), Polynomial.eval₂_C, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, map_mul, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun a =>
      Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 w085608) (h _ (w839864 s _) a)
  have ex : ∃ k, aeval x ((pderiv none)^[k] f) ≠ 0 := ⟨_, top⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun a => Nat.find_spec ex (by rw [a]; exact h0)
  have l := (Nat.find_min' ex top).trans (w575865 s)
  refine ⟨_, (e k).2.mono (Nat.le_add_right _ _) (pow_le_pow_right₀ one_le_two (Nat.add_le_add_left
    (Nat.mul_le_mul_right X (by omega)) X)), not_not.1 (Nat.find_min ex (by omega)), ?_⟩
  have := Nat.find_spec ex
  rwa [hk, Function.iterate_succ_apply'] at this

variable [CharZero F] [Fintype ι] {z : ι → F} {X Z : ℕ}

omit [Fintype ι] in
theorem w256633 [Fintype σ] (h : Stab X Z z) (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X)
    (hm : ∀ j, ¬ Indep (z ∘ w802353 I j) X) : ∃ P, w151962 (X + X * X) Z z I P := by
  have : ∀ j, ∃ P, (w943200 (X + X * X) P ∧ aeval (z ∘ w802353 I j) P = 0 ∧ aeval (z ∘ w802353 I j) (pderiv none P) ≠ 0) ∧
      ∀ s, I s = j → P = MvPolynomial.X none - MvPolynomial.X (some s) := fun j => by
    classical
    by_cases a : ∃ s, I s = j
    · obtain ⟨s, rfl⟩ := a
      exact ⟨_, ⟨(w802456 none (some s)).mono (by omega), by simp [w802353], by simp⟩, fun s' e => by rw [w017588 hI l e]⟩
    · exact (v294300 (x := z ∘ w802353 I j) hI (hm j)).imp fun P b => ⟨b, fun s e => absurd ⟨s, e⟩ a⟩
  choose P a b using this
  exact ⟨P, h σ I hI, fun j => (a j).1, fun j => (a j).2.1, fun j => (a j).2.2, fun s => b _ s rfl⟩

omit [CharZero F] in
theorem ext (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X) : ∃ (n : ℕ) (J : Fin n → ι),
    Indep (z ∘ Sum.elim J I) X ∧ ∀ j, ¬ Indep (z ∘ w802353 (Sum.elim J I) j) X := by
  have w236842 : BddAbove {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fintype.card ι, fun n ⟨J, h⟩ => by
    simpa using Fintype.card_le_of_injective _ ((w017588 h l).comp Sum.inl_injective)⟩
  have ne : 0 ∈ {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fin.elim0, by
    convert w913444 hI (Equiv.emptySum (Fin 0) σ).injective using 1
    exact funext (Sum.rec (fun i => i.elim0) fun _ => rfl)⟩
  obtain ⟨J, w513829⟩ := Nat.sSup_mem ⟨0, ne⟩ w236842
  refine ⟨_, J, w513829, fun j h => Nat.not_succ_le_self _ (le_csSup w236842 ⟨Fin.cons j J, ?_⟩)⟩
  convert w913444 h (e := Sum.elim (Fin.cases none (some ∘ .inl)) (some ∘ .inr))
    (Function.LeftInverse.injective (g := fun o => o.elim (.inl 0) (Sum.map Fin.succ id))
      (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)) using 1
  exact funext (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)

theorem w961102 [Fintype γ] (h : Stab X Z z) (l : 1 ≤ X) (l' : X ≤ Z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι)
    (I : Fin n → γ) (P : _) (Q : _), w151962 (X + X * X) Z z (Sum.elim J (c ∘ I)) P ∧ w151962 (X + X * X) Z (z ∘ c) I Q := by
  obtain ⟨n, I, a, b⟩ := ext (z := z ∘ c) (I := Empty.elim) l fun f _ e => by
    rw [eq_C_of_isEmpty f] at e ⊢
    simpa using e
  obtain ⟨Q, hQ⟩ := w256633 (h.comp c) l (I := I) (w077934 (w913444 a Sum.inl_injective) fun _ => rfl) fun j e => b j
    (w077934 (w913444 e (Option.map_injective (Equiv.sumEmpty (Fin n) Empty).injective))
      (Option.rec rfl (Sum.rec (fun _ => rfl) fun i => i.elim)))
  obtain ⟨ρ, J, a, b⟩ := ext (z := z) (I := c ∘ I) l (w077934 (w028654 hQ.ind l') fun _ => rfl)
  obtain ⟨P, hP⟩ := w256633 h l a b
  exact ⟨ρ, n, J, I, P, Q, hP, hQ⟩

omit [CharZero F] in
theorem w195039 [Fintype σ] (v : ι → F) (I : σ → ι) (j : ι) (f : MvPolynomial (Option σ) ℤ) :
    w269440 z v (rename (w802353 I j) f) = v j * aeval (z ∘ w802353 I j) (pderiv none f) +
      ∑ s, v (I s) * aeval (z ∘ w802353 I j) (pderiv (some s) f) := by
  rw [w472298, w269440, Fintype.sum_option]; rfl

omit [CharZero F] in
theorem w151962.v584265 [Fintype σ] {I : σ → ι} {P} (h : w151962 X Z z I P) {v : ι → F} (w573381 : v ∈ w040741 X z) (h0 : v ∘ I = 0) : v = 0 :=
  funext fun j => by
    have := w573381 _ (w100780 (h.sz j) (w802353 I j)) (by rw [aeval_rename, h.root])
    rw [w195039, Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (show v (I s) = 0 from congrFun h0 s) _, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (h.sep j)

end w056784.w023567
