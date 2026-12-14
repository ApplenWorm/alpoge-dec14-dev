import P.M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216
namespace M
open Polynomial w018216.v568754
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

def mono (de k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (de - k)

@[simp] theorem w175930 (de k : ℕ) : mono de k 0 = k := by simp [mono]
@[simp] theorem w086099 (de k : ℕ) : mono de k 1 = de - k := by simp [mono]

theorem v566950 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    F = ∑ k : Fin (de + 1), MvPolynomial.monomial (mono de k) (F.coeff (mono de k)) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m 0 + m 1 = de
  · have hk : m 0 < de + 1 := by omega
    rw [Finset.sum_eq_single ⟨m 0, hk⟩]
    · have : mono de (m 0) = m := by
        ext i; fin_cases i <;> simp <;> omega
      simp [this]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext (by simpa using congrArg (fun d => d 0) h))
    · simp
  · rw [hF.coeff_eq_zero]
    · symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro h
      apply hm
      subst h
      have := b.isLt
      simp
      omega
    · rw [Finsupp.degree_eq_sum]; simpa [Fin.sum_univ_two] using hm

theorem eval₂_eq {L : Type*} [CommSemiring L] (φ : K →+* L) (v : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ v F =
      ∑ k : Fin (de + 1), φ (F.coeff (mono de k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  conv_lhs => rw [v566950 hF]
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [Fin.prod_univ_two]

theorem v944032 (v : Fin 2 → K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval v F =
      ∑ k : Fin (de + 1), F.coeff (mono de k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) :=
  eval₂_eq (RingHom.id K) v hF

theorem eval₂_smul {L : Type*} [CommSemiring L] (φ : K →+* L) (c : L) (w : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ (c • w) F = c ^ de * MvPolynomial.eval₂ φ w F := by
  rw [eval₂_eq φ _ hF, eval₂_eq φ _ hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) + (de - k) = de := Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)
  have hc : c ^ de = c ^ (k : ℕ) * c ^ (de - k) := by rw [← pow_add, hk]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hc]
  ring

theorem w469190 {L : Type*} [CommSemiring L] (φ : K →+* L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ ![1, 0] F = φ (F.coeff (mono de de)) := by
  rw [eval₂_eq φ _ hF, Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have hb' : de - (b : ℕ) ≠ 0 := by
      have := b.isLt
      have : (b : ℕ) ≠ de := fun h => hb (Fin.ext (by simpa using h))
      omega
    simp [zero_pow hb']
  · simp

theorem w634470 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    w255389 F = ∑ k : Fin (de + 1), Polynomial.C (F.coeff (mono de k)) * Polynomial.X ^ (k : ℕ) := by
  rw [w255389, MvPolynomial.aeval_def, eval₂_eq _ _ hF]
  simp [Polynomial.algebraMap_eq]

theorem w768450 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) (k : Fin (de + 1)) :
    (w255389 F).coeff k = F.coeff (mono de k) := by
  rw [w634470 hF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h.symm)
  · simp

theorem w203061 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (w255389 F).coeff de = F.coeff (mono de de) := by
  simpa using w768450 hF (Fin.last de)

theorem w295534 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (w255389 F).natDegree ≤ de := by
  rw [w634470 hF]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem w135664 {L : Type*} [CommSemiring L] (φ : K →+* L) (t : L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (w255389 F).eval₂ φ t = MvPolynomial.eval₂ φ ![t, 1] F := by
  rw [w634470 hF, eval₂_eq φ _ hF, Polynomial.eval₂_finsetSum]
  simp

theorem w148931 (t : K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (w255389 F).eval t = MvPolynomial.eval ![t, 1] F := by
  rw [← Polynomial.eval₂_id, w135664 (RingHom.id K) t hF]
  rfl

theorem w139524 (t : K) : (![t, 1] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

theorem w611137 (f : w247009 K de) : IsCoprime (w255389 f.F) (w255389 f.G) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (w255389 f.F) (w255389 f.G)).2 fun a => ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, w135664 _ _ f.w408736, w135664 _ _ f.w139859,
    ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def]
  exact f.w458269 _ (w139524 a)

theorem v317994 (f : w247009 K de) :
    f.F.coeff (mono de de) ≠ 0 ∨ f.G.coeff (mono de de) ≠ 0 := by
  have h := f.w458269 ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, w469190 _ f.w408736,
    w469190 _ f.w139859] at h
  rcases h with h | h
  · exact Or.inl fun h0 => h (by rw [h0, map_zero])
  · exact Or.inr fun h0 => h (by rw [h0, map_zero])

theorem w026945 (f : w247009 K de) {E : Type*} [Field E] (φ : K →+* E) (v : Fin 2 → E)
    (w573381 : v ≠ 0) : MvPolynomial.eval₂ φ v f.F ≠ 0 ∨ MvPolynomial.eval₂ φ v f.G ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hv1 : v 1 = 0
  · have w961853 : v 0 ≠ 0 := by
      intro h0; apply w573381; funext i; fin_cases i <;> simp [h0, hv1]
    have w920957 : v = v 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [hv1]
    rw [w920957, eval₂_smul φ _ _ f.w408736, w469190 φ f.w408736] at h1
    rw [w920957, eval₂_smul φ _ _ f.w139859, w469190 φ f.w139859] at h2
    have hp : v 0 ^ de ≠ 0 := pow_ne_zero _ w961853
    rcases v317994 f with h | h
    · exact h (φ.injective (by simpa [hp] using h1))
    · exact h (φ.injective (by simpa [hp] using h2))
  · have w920957 : v = v 1 • ![v 0 / v 1, 1] := by
      funext i
      fin_cases i
      · simp
        field_simp
      · simp
    rw [w920957, eval₂_smul φ _ _ f.w408736, ← w135664 φ _ f.w408736] at h1
    rw [w920957, eval₂_smul φ _ _ f.w139859, ← w135664 φ _ f.w139859] at h2
    have hp : v 1 ^ de ≠ 0 := pow_ne_zero _ hv1
    have e1 : (w255389 f.F).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h1
    have e2 : (w255389 f.G).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h2
    obtain ⟨a, b, hab⟩ := w611137 f
    have := congrArg (Polynomial.eval₂ φ (v 0 / v 1)) hab
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, e1, e2] at this

theorem w830422 (f : w247009 K de) (v : Fin 2 → K) (i : Fin 2) :
    f.v089970 v i = ∑ k : Fin (de + 1),
      w029893 de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  have h0 := v944032 v f.w408736
  have h1 := v944032 v f.w139859
  fin_cases i
  · simpa [w247009.v089970, w029893, mono] using h0
  · simpa [w247009.v089970, w029893, mono] using h1

theorem v834731 (f : w247009 K de) (x : K) :
    f.v089970 ![x, 1] = ![(w255389 f.F).eval x, (w255389 f.G).eval x] := by
  funext i
  fin_cases i <;> simp [w247009.v089970, w148931 x f.w408736, w148931 x f.w139859]

theorem w744018 (f : w247009 K de) (c : K) (v : Fin 2 → K) :
    f.v089970 (c • v) = c ^ de • f.v089970 v := by
  have hs : ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous de →
      MvPolynomial.eval (c • v) P = c ^ de * MvPolynomial.eval v P :=
    fun P hP => eval₂_smul (RingHom.id K) c v hP
  funext i
  fin_cases i <;> simp [w247009.v089970, hs _ f.w408736, hs _ f.w139859]

theorem w097393 (f : w247009 K de) (v : Fin 2 → K) (w573381 : v ≠ 0) : f.v089970 v ≠ 0 := by
  intro h
  rcases w026945 f (RingHom.id K) v w573381 with h' | h'
  · exact h' (by simpa [w247009.v089970] using congrFun h 0)
  · exact h' (by simpa [w247009.v089970] using congrFun h 1)

theorem w776136 : v568754.v132643 := by
  intro K _ de f
  refine ⟨w295534 f.w408736, w295534 f.w139859, w611137 f, ?_, ?_, w830422 f,
    v834731 f, w097393 f, w744018 f⟩
  · rw [w203061 f.w408736, w203061 f.w139859]
    exact v317994 f
  · intro k
    exact ⟨(w768450 f.w408736 k).symm, (w768450 f.w139859 k).symm⟩


theorem w838111 (f : w247009 K de) :
    f.v089970 ![1, 0] = ![f.F.coeff (mono de de), f.G.coeff (mono de de)] := by
  have h0 : MvPolynomial.eval ![1, 0] f.F = _ := w469190 (RingHom.id K) f.w408736
  have h1 : MvPolynomial.eval ![1, 0] f.G = _ := w469190 (RingHom.id K) f.w139859
  funext i
  fin_cases i <;> simp [w247009.v089970, h0, h1]

theorem w773057 (w : Fin 2 → K) (y : Option K) (h : w231031 w = y) :
    w752720 y 1 * w 0 - w752720 y 0 * w 1 = 0 := by
  subst h
  unfold w231031
  split_ifs with h1
  · simp [w752720, h1]
  · simp [w752720, h1]

theorem w328926 (y : Option K) : w752720 y 0 ≠ 0 ∨ w752720 y 1 ≠ 0 := by
  cases y with
  | none => left; simp [w752720]
  | some b => right; simp [w752720]

theorem v708517 (P Q : K[X]) (hde : 1 ≤ de) (w513159 : P.natDegree ≤ de) (w308868 : Q.natDegree ≤ de)
    (hcop : IsCoprime P Q) (htop : P.coeff de ≠ 0 ∨ Q.coeff de ≠ 0) (w253539 w223984 : K)
    (hy : w253539 ≠ 0 ∨ w223984 ≠ 0) (T : Finset (Option K))
    (hsome : ∀ a : K, some a ∈ T → w223984 * P.eval a - w253539 * Q.eval a = 0)
    (hnone : none ∈ T → w223984 * P.coeff de - w253539 * Q.coeff de = 0) : T.card ≤ de := by
  let R : K[X] := Polynomial.C w223984 * P - Polynomial.C w253539 * Q
  have w528665 : R.natDegree ≤ de :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans w513159)
      ((Polynomial.natDegree_C_mul_le _ _).trans w308868))
  have w221876 : R ≠ 0 := by
    intro h0
    have e : Polynomial.C w223984 * P = Polynomial.C w253539 * Q := sub_eq_zero.mp h0
    obtain ⟨a, b, hab⟩ := hcop
    have hc : P.natDegree = 0 ∧ Q.natDegree = 0 := by
      by_cases hy1 : w223984 = 0
      · have hy0 : w253539 ≠ 0 := hy.resolve_right (not_not.mpr hy1)
        have w307765 : Q = 0 := by
          rw [hy1, map_zero, zero_mul] at e
          exact (mul_eq_zero.mp e.symm).resolve_left (Polynomial.C_ne_zero.mpr hy0)
        rw [w307765, mul_zero, add_zero] at hab
        exact ⟨Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right a hab),
          by simp [w307765]⟩
      · have hPc : P = Polynomial.C (w223984⁻¹ * w253539) * Q := by
          rw [map_mul, mul_assoc, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy1, map_one, one_mul]
        have h1 : (a * Polynomial.C (w223984⁻¹ * w253539) + b) * Q = 1 := by rw [← hab, hPc]; ring
        have hQ : Q.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ h1)
        refine ⟨?_, hQ⟩
        rw [hPc]
        exact Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le _ _).trans hQ.le)
    obtain ⟨hc1, w009678⟩ := hc
    have hP0 : P.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have w307765 : Q.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases htop with h | h <;> contradiction
  have hsub : ∀ x ∈ T, x = none ∨ ∃ a ∈ R.roots.toFinset, some a = x := by
    intro x hx
    cases x with
    | none => exact Or.inl rfl
    | some a =>
      right
      refine ⟨a, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots w221876, Polynomial.IsRoot.def]
      simpa [R] using hsome a hx
  by_cases hn : none ∈ T
  · have hlt : R.natDegree < de := by
      refine lt_of_le_of_ne w528665 fun heq => w221876 ?_
      rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, heq]
      simpa [R] using hnone hn
    have hT : T ⊆ insert none (R.roots.toFinset.image some) := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    calc T.card ≤ (insert none (R.roots.toFinset.image some)).card := Finset.card_le_card hT
      _ ≤ (R.roots.toFinset.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ R.roots.toFinset.card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ R.roots.card + 1 := by gcongr; exact Multiset.toFinset_card_le _
      _ ≤ R.natDegree + 1 := by gcongr; exact Polynomial.card_roots' _
      _ ≤ de := by omega
  · have hT : T ⊆ R.roots.toFinset.image some := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · subst h; exact absurd hx hn
      · exact Finset.mem_image_of_mem _ ha
    calc T.card ≤ (R.roots.toFinset.image some).card := Finset.card_le_card hT
      _ ≤ R.roots.toFinset.card := Finset.card_image_le
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ de := w528665

theorem w064545 : v568754.w471836 := by
  intro K _ de f y T hde hT
  refine v708517 (w255389 f.F) (w255389 f.G) hde (w295534 f.w408736) (w295534 f.w139859)
    (w611137 f) ?_ (w752720 y 0) (w752720 y 1) (w328926 y) T ?_ ?_
  · rw [w203061 f.w408736, w203061 f.w139859]
    exact v317994 f
  · intro a ha
    have h0 : w373349 f (some a) = y := hT (some a) ha
    have hp : w752720 (some a) = ![a, 1] := rfl
    rw [w373349, hp, v834731] at h0
    have h := w773057 _ y h0
    simpa using h
  · intro hn
    have h0 : w373349 f none = y := hT none hn
    have hp : w752720 (none : Option K) = ![1, 0] := rfl
    rw [w373349, hp, w838111] at h0
    have h := w773057 _ y h0
    simpa [w203061 f.w408736, w203061 f.w139859] using h

def comp {a b e : ℕ} (f : w247009 K a) (g : w247009 K b) (h : e = b * a) : w247009 K e where
  F := MvPolynomial.bind₁ ![g.F, g.G] f.F
  G := MvPolynomial.bind₁ ![g.F, g.G] f.G
  w408736 := by
    rw [h]
    exact f.w408736.aeval _ fun i => by fin_cases i <;> simp [g.w408736, g.w139859]
  w139859 := by
    rw [h]
    exact f.w139859.aeval _ fun i => by fin_cases i <;> simp [g.w408736, g.w139859]
  w458269 v w573381 := by
    have hw : (fun i => MvPolynomial.aeval v (![g.F, g.G] i)) =
        ![MvPolynomial.aeval v g.F, MvPolynomial.aeval v g.G] := by
      funext i; fin_cases i <;> rfl
    rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁, hw]
    apply f.w458269
    intro h0
    rcases g.w458269 v w573381 with h1 | h1
    · exact h1 (by simpa using congrFun h0 0)
    · exact h1 (by simpa using congrFun h0 1)

theorem w368680 {a b e : ℕ} (f : w247009 K a) (g : w247009 K b) (h : e = b * a)
    (v : Fin 2 → K) : (comp f g h).v089970 v = f.v089970 (g.v089970 v) := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) v (![g.F, g.G] i)) = g.v089970 v := by
    funext i; fin_cases i <;> rfl
  have key : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.eval v (MvPolynomial.bind₁ ![g.F, g.G] P) = MvPolynomial.eval (g.v089970 v) P := by
    intro P
    change MvPolynomial.eval₂Hom (RingHom.id K) v (MvPolynomial.bind₁ ![g.F, g.G] P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (g.v089970 v) P
    rw [MvPolynomial.eval₂Hom_bind₁, hw]
  funext i
  fin_cases i
  · exact key f.F
  · exact key f.G

def w334911 (e : ℕ) (h : e = 1) : w247009 K e where
  F := MvPolynomial.X 0
  G := MvPolynomial.X 1
  w408736 := by rw [h]; exact MvPolynomial.isHomogeneous_X K 0
  w139859 := by rw [h]; exact MvPolynomial.isHomogeneous_X K 1
  w458269 v w573381 := by
    by_contra hc
    simp only [not_or, ne_eq, not_not, MvPolynomial.aeval_X] at hc
    apply w573381
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2

theorem w188862 (e : ℕ) (h : e = 1) (v : Fin 2 → K) : (w334911 (K := K) e h).v089970 v = v := by
  funext i
  fin_cases i <;> simp [w247009.v089970, w334911]

noncomputable def v480059 (f : w247009 K de) : (n : ℕ) → w247009 K (de ^ n)
  | 0 => w334911 _ (pow_zero de)
  | n + 1 => comp f (v480059 f n) (pow_succ de n)

theorem w030919 (f : w247009 K de) (n : ℕ) (v : Fin 2 → K) : (v480059 f n).v089970 v = f.v089970^[n] v := by
  induction n with
  | zero => rw [v480059]; exact w188862 _ _ v
  | succ n ih => rw [v480059, w368680, ih, Function.iterate_succ_apply']

theorem w880060 : v568754.w030224 := fun _ _ _ n f => ⟨v480059 f n, w030919 f n⟩

theorem w048621 : v568754.w456561 := by
  intro K L _ _ _ _ s de f
  refine ⟨⟨MvPolynomial.C 1 * f.F.map s, MvPolynomial.C 1 * f.G.map s, ?_, ?_, ?_⟩, 1, one_ne_zero,
    rfl, rfl⟩
  · simpa using f.w408736.map s
  · simpa using f.w139859.map s
  · intro v w573381
    simp only [map_one, one_mul, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact w026945 f _ v w573381

end M
end w018216
