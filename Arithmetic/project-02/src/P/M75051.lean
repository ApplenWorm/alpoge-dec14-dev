import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w767008

def w399005 {K F : Type} [Field K] [CommRing F] (A : Subring K) (φ : A →+* F) : Prop :=
  ∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0

theorem comp {K K' F : Type} [Field K] [Field K'] [Field F] (V : Subring K) (ψ : V →+* K')
    (hV : w399005 V ψ) (A' : Subring K') (φ' : A' →+* F) (hA' : w399005 A' φ') :
    ∃ (A : Subring K) (φ : A →+* F), w399005 A φ ∧
      ∀ (x : K) (hx : x ∈ V) (hy : ψ ⟨x, hx⟩ ∈ A'), ∃ h : x ∈ A, φ ⟨x, h⟩ = φ' ⟨_, hy⟩ := by
  have cg : ∀ (u v : K') (hu : u ∈ A') (w573381 : v ∈ A'), u = v →
      φ' ⟨u, hu⟩ = φ' ⟨v, w573381⟩ := by
    rintro u v hu w573381 rfl; rfl
  let A : Subring K :=
    { carrier := {x | ∃ h : x ∈ V, ψ ⟨x, h⟩ ∈ A'}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨V.mul_mem ha hb, ?_⟩
        have e : ψ ⟨a * b, V.mul_mem ha hb⟩ = ψ ⟨a, ha⟩ * ψ ⟨b, hb⟩ :=
          map_mul ψ ⟨a, ha⟩ ⟨b, hb⟩
        rw [e]; exact A'.mul_mem ha' hb'
      one_mem' := by
        refine ⟨V.one_mem, ?_⟩
        have e : ψ ⟨1, V.one_mem⟩ = 1 := map_one ψ
        rw [e]; exact A'.one_mem
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨V.add_mem ha hb, ?_⟩
        have e : ψ ⟨a + b, V.add_mem ha hb⟩ = ψ ⟨a, ha⟩ + ψ ⟨b, hb⟩ :=
          map_add ψ ⟨a, ha⟩ ⟨b, hb⟩
        rw [e]; exact A'.add_mem ha' hb'
      zero_mem' := by
        refine ⟨V.zero_mem, ?_⟩
        have e : ψ ⟨0, V.zero_mem⟩ = 0 := map_zero ψ
        rw [e]; exact A'.zero_mem
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨V.neg_mem ha, ?_⟩
        have e : ψ ⟨-a, V.neg_mem ha⟩ = -ψ ⟨a, ha⟩ := map_neg ψ ⟨a, ha⟩
        rw [e]; exact A'.neg_mem ha' }
  have w030833 : A ≤ V := fun x hx => hx.1
  have hmem : ∀ x : A, ψ.comp (Subring.inclusion w030833) x ∈ A' := fun x => x.2.2
  let φ : A →+* F := φ'.comp ((ψ.comp (Subring.inclusion w030833)).codRestrict A' hmem)
  have hφ : ∀ (x : K) (h : x ∈ A), φ ⟨x, h⟩ = φ' ⟨ψ ⟨x, h.1⟩, h.2⟩ :=
    fun _ _ => rfl
  refine ⟨A, φ, fun a => ?_, fun x hx hy => ⟨⟨hx, hy⟩, rfl⟩⟩
  rcases hV a with ha | ⟨hinv, h0⟩
  · by_cases hψ : ψ ⟨a, ha⟩ ∈ A'
    · exact Or.inl ⟨ha, hψ⟩
    rcases hA' (ψ ⟨a, ha⟩) with h | ⟨h1, h2⟩
    · exact absurd h hψ
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hψ ((map_zero ψ : ψ 0 = 0) ▸ A'.zero_mem)
    rcases hV a⁻¹ with hi | ⟨hii, w783849⟩
    · have e : ψ ⟨a⁻¹, hi⟩ = (ψ ⟨a, ha⟩)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        have e2 : ψ ⟨a⁻¹ * a, V.mul_mem hi ha⟩ = ψ ⟨a⁻¹, hi⟩ * ψ ⟨a, ha⟩ :=
          map_mul ψ ⟨a⁻¹, hi⟩ ⟨a, ha⟩
        rw [← e2]
        have w694113 : (⟨a⁻¹ * a, V.mul_mem hi ha⟩ : V) = 1 := Subtype.ext (inv_mul_cancel₀ ha0)
        rw [w694113, map_one]
      have w050955 : a⁻¹ ∈ A := ⟨hi, e ▸ h1⟩
      refine Or.inr ⟨w050955, ?_⟩
      rw [hφ, ← h2]
      exact cg _ _ _ _ e
    · exfalso
      apply hψ
      have e : ψ ⟨a, ha⟩ = 0 := by
        rw [← w783849]
        have w033666 : (⟨a, ha⟩ : V) = ⟨a⁻¹⁻¹, hii⟩ := Subtype.ext (inv_inv a).symm
        rw [w033666]
      rw [e]; exact A'.zero_mem
  · have w050955 : a⁻¹ ∈ A := ⟨hinv, h0 ▸ A'.zero_mem⟩
    refine Or.inr ⟨w050955, ?_⟩
    rw [hφ, ← map_zero φ']
    exact cg _ _ _ _ h0

theorem w046997 {R K K' : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field K'] (P : Ideal R) [hP : P.IsPrime] (f : R →+* K')
    (hf : ∀ a, f a = 0 ↔ a ∈ P) (t : R) (ht : t ∈ P)
    (w554030 : ∀ a, a ≠ 0 → ∃ r a', a = t ^ r * a' ∧ a' ∉ P) :
    ∃ (V : Subring K) (ψ : V →+* K'), w399005 V ψ ∧
      ∀ a : R, ∃ h : algebraMap R K a ∈ V, ψ ⟨_, h⟩ = f a := by
  classical
  have hinj := IsFractionRing.injective R K
  have w055743 : ∀ b, b ∉ P → algebraMap R K b ≠ 0 := fun b hb h => hb (by
    rw [(map_eq_zero_iff _ hinj).1 h]; exact P.zero_mem)
  have hfb : ∀ b, b ∉ P → f b ≠ 0 := fun b hb h => hb ((hf b).1 h)
  have h1 : (1 : R) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
  have hmul : ∀ b d, b ∉ P → d ∉ P → b * d ∉ P := fun b d hb hd h => by
    rcases hP.mem_or_mem h with h | h
    exacts [hb h, hd h]
  let V : Subring K :=
    { carrier := {x | ∃ a b, b ∉ P ∧ x * algebraMap R K b = algebraMap R K a}
      mul_mem' := by
        rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
        refine ⟨a * c, b * d, hmul b d hb hd, ?_⟩
        rw [map_mul, map_mul, ← hx, ← hy]; ring
      one_mem' := ⟨1, 1, h1, by simp⟩
      add_mem' := by
        rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
        refine ⟨a * d + c * b, b * d, hmul b d hb hd, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]; ring
      zero_mem' := ⟨0, 1, h1, by simp⟩
      neg_mem' := by
        rintro x ⟨a, b, hb, hx⟩
        exact ⟨-a, b, hb, by rw [map_neg, ← hx]; ring⟩ }
  have hV : ∀ x : V, ∃ a b, b ∉ P ∧ (x : K) * algebraMap R K b = algebraMap R K a :=
    fun x => x.2
  choose num den hden hnum using hV
  have key : ∀ (x : V) a b, b ∉ P → (x : K) * algebraMap R K b = algebraMap R K a →
      f (num x) / f (den x) = f a / f b := by
    intro x a b hb hx
    have e : num x * b = a * den x := by
      apply hinj
      rw [map_mul, map_mul, ← hx, ← hnum x]; ring
    rw [div_eq_div_iff (hfb _ (hden x)) (hfb _ hb), ← map_mul, ← map_mul, e]
  let ψ : V →+* K' :=
    { toFun := fun x => f (num x) / f (den x)
      map_one' := by
        show f (num 1) / f (den 1) = 1
        rw [key 1 1 1 h1 (by simp), map_one, div_one]
      map_mul' := fun x y => by
        show f (num (x * y)) / f (den (x * y)) = f (num x) / f (den x) * (f (num y) / f (den y))
        rw [key (x * y) (num x * num y) (den x * den y) (hmul _ _ (hden x) (hden y))
          (by rw [Subring.coe_mul, map_mul, map_mul, ← hnum x, ← hnum y]; ring),
          map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        show f (num 0) / f (den 0) = 0
        rw [key 0 0 1 h1 (by simp), map_zero, zero_div]
      map_add' := fun x y => by
        show f (num (x + y)) / f (den (x + y)) = f (num x) / f (den x) + f (num y) / f (den y)
        rw [key (x + y) (num x * den y + num y * den x) (den x * den y)
          (hmul _ _ (hden x) (hden y))
          (by
            rw [Subring.coe_add, map_add, map_mul, map_mul, map_mul, ← hnum x, ← hnum y]; ring),
          div_add_div _ _ (hfb _ (hden x)) (hfb _ (hden y)), map_add, map_mul, map_mul, map_mul]
        ring }
  have hψ : ∀ (x : K) (hx : x ∈ V) a b, b ∉ P → x * algebraMap R K b = algebraMap R K a →
      ψ ⟨x, hx⟩ = f a / f b := fun x hx a b hb h => key ⟨x, hx⟩ a b hb h
  have hft : f t = 0 := (hf t).2 ht
  refine ⟨V, ψ, fun z => ?_, fun a => ⟨⟨a, 1, h1, by simp⟩, ?_⟩⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have w021028 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    by_cases ha : a = 0
    · left; rw [ha, map_zero, zero_div]; exact V.zero_mem
    obtain ⟨r, a', rfl, ha'⟩ := w554030 a ha
    obtain ⟨s, b', rfl, hb'⟩ := w554030 b w021028
    have hA : algebraMap R K (t ^ r * a') ≠ 0 := (map_ne_zero_iff _ hinj).2 ha
    have hB : algebraMap R K (t ^ s * b') ≠ 0 := (map_ne_zero_iff _ hinj).2 w021028
    rw [map_mul, map_pow] at hA hB
    have hTs : algebraMap R K t ^ s ≠ 0 := left_ne_zero_of_mul hB
    have w351038 : algebraMap R K t ^ r ≠ 0 := left_ne_zero_of_mul hA
    have w878976 := w055743 b' hb'
    have w916769 := w055743 a' ha'
    rcases le_or_gt s r with h | h
    · left
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨t ^ k * a', b', hb', ?_⟩
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, pow_add]
      field_simp
    · right
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
      have hk : k ≠ 0 := by omega
      have hx : (algebraMap R K (t ^ r * a') / algebraMap R K (t ^ (r + k) * b'))⁻¹ *
          algebraMap R K a' = algebraMap R K (t ^ k * b') := by
        rw [inv_div, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, pow_add]
        field_simp
      have w264864 : (algebraMap R K (t ^ r * a') / algebraMap R K (t ^ (r + k) * b'))⁻¹ ∈ V :=
        ⟨t ^ k * b', a', ha', hx⟩
      refine ⟨w264864, ?_⟩
      rw [hψ _ w264864 (t ^ k * b') a' ha' hx, map_mul, map_pow, hft, zero_pow hk, zero_mul, zero_div]
  · rw [hψ _ _ a 1 h1 (by simp), map_one, div_one]

theorem v349721 {F R : Type} [Field F] [CommRing R] [Algebra F R] (D : Derivation F R R)
    (t c : R) (ht : D t = 1) (k : ℕ) :
    (⇑D)^[k + 1] (t * c) = t * (⇑D)^[k + 1] c + (k + 1 : ℕ) • (⇑D)^[k] c := by
  induction k with
  | zero =>
    simp [Derivation.leibniz, ht]
  | succ k ih =>
    have e1 : (⇑D)^[k + 1 + 1] (t * c) = D ((⇑D)^[k + 1] (t * c)) :=
      Function.iterate_succ_apply' _ _ _
    have e2 : (⇑D)^[k + 1 + 1] c = D ((⇑D)^[k + 1] c) := Function.iterate_succ_apply' _ _ _
    have w694113 : (⇑D)^[k + 1] c = D ((⇑D)^[k] c) := Function.iterate_succ_apply' _ _ _
    rw [e1, ih, e2, map_add, Derivation.leibniz, ht, map_nsmul, ← w694113, nsmul_eq_mul, nsmul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    push_cast
    ring

theorem w808952 {F R : Type} [Field F] [CharZero F] [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Algebra F R] (D : Derivation F R R) (t : R) (ht : D t = 1)
    (htop : Ideal.span {t} ≠ ⊤) (c : R) (hc : t * c = 0) : c = 0 := by
  have step : ∀ k, (⇑D)^[k] c =
      t * (algebraMap F R (-((k + 1 : ℕ) : F)⁻¹) * (⇑D)^[k + 1] c) := by
    intro k
    have h := v349721 D t c ht k
    rw [hc, Function.iterate_fixed (map_zero D), nsmul_eq_mul,
      ← map_natCast (algebraMap F R)] at h
    have hk : ((k + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    have e : algebraMap F R ((k + 1 : ℕ) : F)⁻¹ * algebraMap F R ((k + 1 : ℕ) : F) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hk, map_one]
    rw [map_neg]
    linear_combination (-algebraMap F R ((k + 1 : ℕ) : F)⁻¹) * h + (-(⇑D)^[k] c) * e
  have hmem : ∀ j k, (⇑D)^[k] c ∈ Ideal.span {t} ^ j := by
    intro j
    induction j with
    | zero => intro k; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ j ih =>
      intro k
      rw [step k, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) (Ideal.mul_mem_left _ _ (ih _))
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ htop, Ideal.mem_iInf]
  exact fun j => hmem j 0

theorem w274581 {F R : Type} [Field F] [CharZero F] [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Algebra F R] (D : Derivation F R R) (t : R) (ht : D t = 1)
    (htop : Ideal.span {t} ≠ ⊤) (r : ℕ) : ∀ c : R, t ^ r * c = 0 → c = 0 := by
  induction r with
  | zero => intro c hc; rwa [pow_zero, one_mul] at hc
  | succ r ih =>
    intro c hc
    apply w808952 D t ht htop c
    apply ih
    rw [← mul_assoc, ← pow_succ, hc]

theorem w546601 {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (t : R)
    (htop : Ideal.span {t} ≠ ⊤) (a : R) (ha : a ≠ 0) :
    ∃ r a', a = t ^ r * a' ∧ a' ∉ Ideal.span {t} := by
  classical
  have hex : ∃ k, a ∉ Ideal.span {t} ^ k := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply ha
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ htop, Ideal.mem_iInf]
    exact h
  have hk : a ∉ Ideal.span {t} ^ Nat.find hex := Nat.find_spec hex
  have w532320 : Nat.find hex ≠ 0 := by
    intro h
    apply hk
    rw [h, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hr' : a ∈ Ideal.span {t} ^ r := not_not.1 (Nat.find_min hex (by omega))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hr'
  obtain ⟨a', ha'⟩ := hr'
  refine ⟨r, a', by rw [← ha', mul_comm], fun h => hk ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [hr, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨b, by rw [← ha']; ring⟩

def w754134 {F R : Type} [Field F] [CommRing R] [Algebra F R] (I : Ideal R)
    (d : Derivation F R R) (x : R ⧸ I) : R ⧸ I :=
  Ideal.Quotient.mk I (d (Ideal.Quotient.mk_surjective x).choose)

theorem w457677 {F R : Type} [Field F] [CommRing R] [Algebra F R] (I : Ideal R)
    (d : Derivation F R R) (h : ∀ a ∈ I, d a ∈ I) (a : R) :
    w754134 I d (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (d a) := by
  unfold w754134
  have hc := (Ideal.Quotient.mk_surjective (I := I) (Ideal.Quotient.mk I a)).choose_spec
  rw [Ideal.Quotient.eq] at hc ⊢
  rw [← map_sub]
  exact h _ hc

def w794140 {F R : Type} [Field F] [CommRing R] [Algebra F R] (I : Ideal R)
    (d : Derivation F R R) (h : ∀ a ∈ I, d a ∈ I) : Derivation F (R ⧸ I) (R ⧸ I) :=
  Derivation.mk'
    { toFun := w754134 I d
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_add, w457677 I d h, w457677 I d h, w457677 I d h, map_add, map_add]
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.id_apply, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
          w457677 I d h, w457677 I d h, ← Algebra.smul_def, d.map_smul, Algebra.smul_def,
          map_mul, Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def] }
    (fun x y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change w754134 I d (Ideal.Quotient.mk I a * Ideal.Quotient.mk I b) =
        Ideal.Quotient.mk I a • w754134 I d (Ideal.Quotient.mk I b) +
          Ideal.Quotient.mk I b • w754134 I d (Ideal.Quotient.mk I a)
      rw [← map_mul, w457677 I d h, w457677 I d h, w457677 I d h, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul])

theorem w730637 {F R : Type} [Field F] [CommRing R] [Algebra F R] (I : Ideal R)
    (d : Derivation F R R) (h : ∀ a ∈ I, d a ∈ I) (a : R) :
    w794140 I d h (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (d a) :=
  w457677 I d h a

end w767008

theorem w767008 : w103460 := by
  intro n
  induction n with
  | zero =>
    intro F R _ _ _ _ _ ev t D h1 h2 h3
    have hinj : Function.Injective ev := by
      refine (injective_iff_map_eq_zero ev).2 fun a h => ?_
      have := (h2 a).1 h
      rwa [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at this
    have hdom : IsDomain R := hinj.isDomain ev.toRingHom
    refine ⟨hdom, fun K _ _ _ => ?_⟩
    let g : K →+* F := IsFractionRing.lift (g := ev.toRingHom) hinj
    refine ⟨⊤, g.comp (⊤ : Subring K).subtype, fun a => Or.inl trivial, fun a => ⟨trivial, ?_⟩⟩
    exact IsFractionRing.lift_algebraMap (g := ev.toRingHom) hinj a
  | succ n ih =>
    intro F R _ _ _ _ _ ev t D h1 h2 h3
    classical
    have hnt : Nontrivial R := nontrivial_of_ne 1 0 fun h => by
      have := congrArg ev h
      simp at this
    have hloc : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
      by_cases ha : ev a = 0
      · right; apply h1; simp [ha]
      · left; exact h1 a ha
    let P : Ideal R := Ideal.span {t 0}
    have w704251 : P ≤ Ideal.span (Set.range t) :=
      Ideal.span_mono (Set.singleton_subset_iff.2 ⟨0, rfl⟩)
    have w000881 : ∀ a ∈ P, ev a = 0 := fun a ha => (h2 a).2 (w704251 ha)
    have htop : P ≠ ⊤ := fun h => by
      have h1P : (1 : R) ∈ P := h ▸ Submodule.mem_top
      have := w000881 1 h1P
      simp at this
    have hD0 : D 0 (t 0) = 1 := by simpa using h3 0 0
    have w462571 := w767008.w274581 (D 0) (t 0) hD0 htop
    have w554030 := w767008.w546601 (t 0) htop
    have hpres : ∀ i : Fin n, ∀ a ∈ P, D i.succ a ∈ P := by
      intro i a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have h0 : D i.succ (t 0) = 0 := by simpa [Fin.succ_ne_zero] using h3 i.succ 0
      rw [Derivation.leibniz, h0, smul_zero, zero_add, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    let w521630 : R ⧸ P →ₐ[F] F := Ideal.Quotient.liftₐ P ev w000881
    have w597734 : ∀ a, w521630 (Ideal.Quotient.mk P a) = ev a := fun a => rfl
    let t' : Fin n → R ⧸ P := fun i => Ideal.Quotient.mk P (t i.succ)
    let D' : Fin n → Derivation F (R ⧸ P) (R ⧸ P) :=
      fun i => w767008.w794140 P (D i.succ) (hpres i)
    have w860464 : ∀ x, w521630 x ≠ 0 → IsUnit x := by
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [w597734] at hx
      exact (h1 a hx).map (Ideal.Quotient.mk P)
    have w477261 : Ideal.span (Set.range t') =
        (Ideal.span (Set.range fun i : Fin n => t i.succ)).map (Ideal.Quotient.mk P) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    have hsup : Ideal.span (Set.range fun i : Fin n => t i.succ) ⊔ P =
        Ideal.span (Set.range t) := by
      refine le_antisymm (sup_le (Ideal.span_mono ?_) w704251) (Ideal.span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
      · rintro _ ⟨i, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        · exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
    have h2' : ∀ x, w521630 x = 0 ↔ x ∈ Ideal.span (Set.range t') := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [w597734, w477261, Ideal.mem_quotient_iff_mem_sup, hsup]
      exact h2 a
    have w977972 : ∀ a i, D' a (t' i) = if a = i then 1 else 0 := by
      intro a i
      show w767008.w794140 P (D a.succ) (hpres a) (Ideal.Quotient.mk P (t i.succ)) = _
      rw [w767008.w730637, h3]
      by_cases hai : a = i
      · simp [hai]
      · simp [hai]
    obtain ⟨w684318, w525010⟩ := ih F (R ⧸ P) w521630 t' D' w860464 h2' w977972
    have hPprime : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).1 w684318
    have hdom : IsDomain R := by
      have : NoZeroDivisors R := ⟨fun {a b} hab => by
        by_cases ha0 : a = 0
        · exact Or.inl ha0
        by_cases w055743 : b = 0
        · exact Or.inr w055743
        exfalso
        obtain ⟨r, a', rfl, ha'⟩ := w554030 a ha0
        obtain ⟨s, b', rfl, hb'⟩ := w554030 b w055743
        have e : t 0 ^ (r + s) * (a' * b') = 0 := by rw [← hab]; ring
        have e' := w462571 (r + s) _ e
        rcases hPprime.mem_or_mem (show a' * b' ∈ P from e' ▸ P.zero_mem) with h | h
        exacts [ha' h, hb' h]⟩
      exact NoZeroDivisors.to_isDomain R
    refine ⟨hdom, fun K _ _ _ => ?_⟩
    obtain ⟨A', φ', hA', hc'⟩ := w525010 (FractionRing (R ⧸ P))
    let f : R →+* FractionRing (R ⧸ P) :=
      (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P)
    have hf : ∀ a, f a = 0 ↔ a ∈ P := by
      intro a
      rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
        Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨V, ψ, hV, hψ⟩ := w767008.w046997 (K := K) P f hf (t 0)
      (Ideal.mem_span_singleton_self _) w554030
    obtain ⟨A, φ, hA, hφ⟩ := w767008.comp V ψ hV A' φ' hA'
    refine ⟨A, φ, hA, fun a => ?_⟩
    obtain ⟨h, w293929⟩ := hψ a
    obtain ⟨h', hφ'⟩ := hc' (Ideal.Quotient.mk P a)
    have hy : ψ ⟨_, h⟩ ∈ A' := by rw [w293929]; exact h'
    obtain ⟨h'', e⟩ := hφ _ h hy
    refine ⟨h'', ?_⟩
    rw [e, ← w597734 a, ← hφ']
    have cg : ∀ (u v : FractionRing (R ⧸ P)) (hu : u ∈ A') (w573381 : v ∈ A'), u = v →
        φ' ⟨u, hu⟩ = φ' ⟨v, w573381⟩ := by
      rintro u v hu w573381 rfl; rfl
    exact cg _ _ _ _ w293929

end w439130.w633140
