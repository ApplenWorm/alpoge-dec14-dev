import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w470676

lemma w500799 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℤ) : w (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (by simp)
    (fun a => map_neg_eq_map w a) hw

lemma w448604 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℕ) : w (n : K) ≤ 1 := by
  simpa using w500799 w hw (n : ℤ)

lemma v679772 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : m ∣ n) : w (n : K) ≤ w (m : K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (w500799 w hw k)

lemma w354175 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : IsCoprime m n) : w (m : K) = 1 ∨ w (n : K) = 1 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : (a : K) * m + (b : K) * n = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have key := hw ((a : K) * m) ((b : K) * n)
  rw [h1, map_one, map_mul, map_mul] at key
  have ha := w500799 w hw a
  have hb := w500799 w hw b
  have hm1 := w500799 w hw m
  have hn1 := w500799 w hw n
  have e1 : w (a : K) * w (m : K) ≤ w (m : K) :=
    mul_le_of_le_one_left (w.nonneg _) ha
  have e2 : w (b : K) * w (n : K) ≤ w (n : K) :=
    mul_le_of_le_one_left (w.nonneg _) hb
  by_contra hc
  push Not at hc
  have : max (w (a : K) * w (m : K)) (w (b : K) * w (n : K)) < 1 :=
    max_lt (lt_of_le_of_lt e1 (lt_of_le_of_ne hm1 hc.1))
      (lt_of_le_of_lt e2 (lt_of_le_of_ne hn1 hc.2))
  linarith

lemma v766686 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {n : ℤ} (hn : n ≠ 0) (h : w (n : K) < 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ n ∧ w (p : K) < 1 := by
  by_contra hc
  push Not at hc
  have habs : w ((n.natAbs : ℕ) : K) = w (n : K) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice n with h' | h' <;> rw [h']
    push_cast
    exact map_neg_eq_map w (n : K)
  have w728137 : ((n.natAbs : ℕ) : K) =
      ∏ p ∈ n.natAbs.primeFactors, (p : K) ^ n.natAbs.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have w313712 : w ((n.natAbs : ℕ) : K) = 1 := by
    rw [w728137, AbsoluteValue.map_prod]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : (p : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    rw [map_pow, le_antisymm (w448604 w hw p) (hc p hpp hdvd), one_pow]
  linarith

end w470676

namespace w470676

def v804236 (a b : ℤ) : ℕ := ∏ p ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors, p

lemma w343682 (a b : ℤ) : 0 < v804236 a b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos

lemma w722435 (a b : ℤ) : (v804236 a b : ℤ) ∣ b := by
  refine Int.natCast_dvd.mpr (dvd_trans ?_ (Nat.prod_primeFactors_dvd _))
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

lemma w267648 {a : ℤ} (ha : a ≠ 0) (b : ℤ) : IsCoprime (v804236 a b : ℤ) a := by
  have hcop : Nat.Coprime (v804236 a b) a.natAbs := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp' := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd =>
      hp'.2 (Nat.mem_primeFactors.mpr ⟨hpp, hd, Int.natAbs_ne_zero.mpr ha⟩)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hcop

lemma w540595 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : w570589 (a * b) = w570589 a * v804236 a b := by
  unfold w570589 v804236
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb), ← Finset.union_sdiff_self_eq_union,
    Finset.prod_union Finset.disjoint_sdiff]
  push_cast
  rfl

lemma w033886 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {a b : ℤ} (hb : b ≠ 0) {l : ℕ} (hl : l.Prime) (hlb : (l : ℤ) ∣ b) (hla : ¬ (l : ℤ) ∣ a)
    (hwl : w (l : K) < 1) : w (v804236 a b : K) = w (l : K) := by
  have hl' : l ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors := by
    rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    exact ⟨⟨hl, Int.natCast_dvd.mp hlb, Int.natAbs_ne_zero.mpr hb⟩,
      fun h => hla (Int.natCast_dvd.mpr h.2.1)⟩
  unfold v804236
  rw [← Finset.mul_prod_erase _ _ hl', Nat.cast_mul, map_mul]
  set S := (b.natAbs.primeFactors \ a.natAbs.primeFactors).erase l
  have hc : IsCoprime (l : ℤ) ((∏ x ∈ S, x : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    exact (Nat.coprime_primes hl
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp'.2).1)).mpr (Ne.symm hp'.1)
  rcases w354175 w hw hc with h | h
  · simp only [Int.cast_natCast] at h
    linarith
  · simp only [Int.cast_natCast] at h
    rw [h, mul_one]

end w470676

namespace w470676

lemma w598102 {x y : ℝ} (hx1 : x ≤ 1) (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

lemma w679421 {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x ≤ a ^ 2)
    (h2 : x ≤ b ^ 2) : x ≤ a * b := by
  have h3 : x ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h1 h2 hx (sq_nonneg a)
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg ha hb) two_ne_zero).mp h3

lemma w185057 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : w571829) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : w905247 f α) :
    w ((((f.discr : ℚ) / (v804236 f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)) : ℚ)) : K) ≤
      v225305 w α ^ (d * (d - 1)) := by
  obtain ⟨h1, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ v225305 w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hP0 : (0 : ℝ) < w (v804236 f.discr f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast (w343682 _ _).ne')
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hP0 _)]
  by_cases h : w (v804236 f.discr f.leadingCoeff : K) = 1
  · rw [h, one_pow, mul_one]
    exact h1
  · have hD1 : w (f.discr : K) = 1 := by
      rcases w354175 w hw (w267648 hD f.leadingCoeff) with h' | h'
      · simp only [Int.cast_natCast] at h'
        exact absurd h' h
      · exact h'
    have hle : w (f.leadingCoeff : K) ≤ w (v804236 f.discr f.leadingCoeff : K) := by
      have := v679772 w hw (w722435 f.discr f.leadingCoeff)
      simpa only [Int.cast_natCast] using this
    rw [hD1] at h2 ⊢
    have w456188 : 1 ≤ w (f.leadingCoeff : K) * v225305 w α :=
      (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg (w.nonneg _) hW) two_ne_zero).mp
        (by simpa using h2)
    have w755951 : 1 ≤ v225305 w α * w (v804236 f.discr f.leadingCoeff : K) := by
      nlinarith
    rw [← mul_pow]
    exact one_le_pow₀ w755951

lemma w148186 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : w571829) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (α : Fin d → K) (hα : w905247 f α) :
    w ((((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2 : ℚ)) : K) ≤ v225305 w α ^ 2 := by
  obtain ⟨-, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have w671926 : (0 : ℝ) < w (f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast leadingCoeff_ne_zero.mpr hf)
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos w671926 _)]
  nlinarith

end w470676

namespace w470676

lemma w558104 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : w571829) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : w905247 f α) :
    w ((((d : ℚ) * f.discr / ((f.leadingCoeff : ℚ) * (v804236 f.leadingCoeff f.discr : ℚ)) : ℚ)) :
      K) ≤ v225305 w α ^ 1 := by
  obtain ⟨-, h2, h3⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ v225305 w α := Real.iSup_nonneg fun _ => w.nonneg _
  have w671926 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have w056385 : (0 : ℝ) < w (f.leadingCoeff : K) := w.pos (by exact_mod_cast w671926)
  have w669210 : (0 : ℝ) < w (f.discr : K) := w.pos (by exact_mod_cast hD)
  have hP0 : (0 : ℝ) < w (v804236 f.leadingCoeff f.discr : K) :=
    w.pos (by exact_mod_cast (w343682 _ _).ne')
  have w110546 := w448604 w hw d
  have hD1 := w500799 w hw f.discr
  have hA1 := w500799 w hw f.leadingCoeff
  have w807260 := w.nonneg (d : K)
  push_cast
  rw [map_div₀, map_mul, map_mul, pow_one, div_le_iff₀ (mul_pos w056385 hP0)]
  by_cases hA : w (f.leadingCoeff : K) < 1
  · have hP : w (v804236 f.leadingCoeff f.discr : K) = 1 := by
      rcases w354175 w hw (w267648 w671926 f.discr) with h | h
      · simpa only [Int.cast_natCast] using h
      · exact absurd h hA.ne
    rw [hP, mul_one]
    have := w598102 hD1 (mul_nonneg w056385.le hW) h2
    nlinarith
  · have hA' : w (f.leadingCoeff : K) = 1 := le_antisymm hA1 (not_lt.mp hA)
    rw [hA', one_mul] at h2 ⊢
    have w704251 : w (f.discr : K) ≤ w (v804236 f.leadingCoeff f.discr : K) := by
      have := v679772 w hw (w722435 f.leadingCoeff f.discr)
      simpa only [Int.cast_natCast] using this
    by_cases w537358 : 1 ≤ v225305 w α
    · nlinarith
    · push Not at w537358
      have w305860 : v225305 w α ^ 2 ≤ v225305 w α := by nlinarith
      have w862861 : w (f.discr : K) < 1 := by nlinarith
      obtain ⟨l, hl, w970660, hwl⟩ := v766686 w hw hD w862861
      have w403622 : ¬ (l : ℤ) ∣ f.leadingCoeff := fun h => by
        have := v679772 w hw h
        simp only [Int.cast_natCast] at this
        linarith
      rw [w033886 w hw hD hl w970660 w403622 hwl]
      have w955185 : (0 : ℝ) < w (l : K) := w.pos (by exact_mod_cast hl.ne_zero)
      by_cases hdl : w (d : K) < 1
      · have w760782 : (l : ℤ) ∣ (d : ℤ) := by
          by_contra hnd
          have hcop : IsCoprime (l : ℤ) (d : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr
              fun h => hnd (Int.natCast_dvd_natCast.mpr h))
          rcases w354175 w hw hcop with h | h <;> simp only [Int.cast_natCast] at h <;>
            linarith
        have w484462 : w (d : K) ≤ w (l : K) := by
          have := v679772 w hw w760782
          simpa only [Int.cast_natCast] using this
        nlinarith
      · have hd' : w (d : K) = 1 := le_antisymm w110546 (not_lt.mp hdl)
        have w977972 := h3 l hl hwl (by rw [map_mul, hd', hA', one_mul]) w537358
        have w462571 : w (l : K) ^ (d - 1) ≤ w (l : K) ^ 2 :=
          pow_le_pow_of_le_one w955185.le hwl.le (by omega)
        have := w679421 w669210.le w955185.le hW (by linarith) h2
        rw [hd']
        nlinarith

end w470676

namespace w470676

lemma v708288 {f : ℤ[X]} {α : ℂ} (h : α ∈ f.rootSet ℂ) :
    α ∈ (f.map (algebraMap ℤ ℂ)).roots := by
  classical
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def] at h
  exact h

lemma w164370 {s : Multiset ℂ} {α β : ℂ} (ha : α ∈ s) (hb : β ∈ s) (w713276 : α ≠ β) :
    α ::ₘ β ::ₘ 0 ≤ s := by
  refine (Multiset.le_iff_subset (by simp [w713276])).mpr fun x hx => ?_
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

lemma w707525 {f : ℤ[X]} (hf : f.natDegree ≤ 1) {α β : ℂ} (ha : α ∈ f.rootSet ℂ)
    (hb : β ∈ f.rootSet ℂ) : α = β := by
  by_contra w713276
  have h := Multiset.card_le_card (w164370 (v708288 ha) (v708288 hb) w713276)
  have h2 := Polynomial.card_roots' (f.map (algebraMap ℤ ℂ))
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at h2
  simp only [Multiset.card_cons, Multiset.card_zero] at h
  omega

lemma w215520 (w758293 : w056826) {f : ℤ[X]} (hfd : f.natDegree = 2) {α β : ℂ}
    (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (w713276 : α ≠ β) :
    (f.discr : ℂ) = (f.leadingCoeff : ℂ) ^ 2 * (α - β) ^ 2 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hinj : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
  have hgd : (f.map (algebraMap ℤ ℂ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hfd]
  have hcard : Multiset.card (f.map (algebraMap ℤ ℂ)).roots = (f.map (algebraMap ℤ ℂ)).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hroots : (f.map (algebraMap ℤ ℂ)).roots = α ::ₘ β ::ₘ 0 :=
    (Multiset.eq_of_le_of_card_le (w164370 (v708288 ha) (v708288 hb) w713276)
      (by rw [hcard, hgd]; simp)).symm
  have hIs : w905247 f ![α, β] := by
    unfold w905247
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hroots, Polynomial.leadingCoeff_map_of_injective hinj] at this
    rw [← this]
    simp [Fin.prod_univ_two]
  obtain ⟨-, h⟩ := w758293 ℤ ℂ f 2 ![α, β] hf hIs
  have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [Fin.prod_univ_two, e0, e1] at h
  exact h

end w470676

namespace w470676

lemma w274676 {x B a b r : ℝ} (ha : x ≤ B * a * r) (hb : x ≤ B * b * r) :
    x ≤ B * min a b * r := by
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

lemma w827313 {x w708367 R w819003 w362988 P Y w396367 : ℝ} (hBc : 0 ≤ w708367) (w402961 : 0 ≤ w819003) (w288570 : 0 ≤ w362988)
    (hY : 0 ≤ Y) (hP : 0 < P) (hd : 1 ≤ w396367) (hR : R = w362988 * P)
    (h : x ≤ w708367 * (R * w819003) * (Y / P)) : x ≤ w708367 * w396367 * (w362988 * Y) * w819003 := by
  have e : w708367 * (w362988 * P * w819003) * (Y / P) = w708367 * (w362988 * Y) * w819003 := by
    field_simp
  rw [hR, e] at h
  have : 0 ≤ w708367 * (w362988 * Y) * w819003 := by positivity
  nlinarith

lemma w029163 {x w708367 R w819003 w365380 w362988 Y a w396367 : ℝ} (hBc : 0 ≤ w708367) (w402961 : 0 ≤ w819003) (hY : 0 ≤ Y)
    (ha : 0 < a) (hd : 1 ≤ w396367) (hR : R ≤ w365380 * w362988) (w221876 : 0 ≤ R)
    (h : x ≤ w708367 * (R * w819003) * (Y / a)) : a * x ≤ w708367 * w396367 * w365380 * (w362988 * Y) * w819003 := by
  have e : a * (w708367 * (R * w819003) * (Y / a)) = w708367 * R * Y * w819003 := by
    field_simp
  have h1 : a * x ≤ w708367 * R * Y * w819003 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  have h2 : w708367 * R * Y * w819003 ≤ w708367 * (w365380 * w362988) * Y * w819003 := by
    gcongr
  have : 0 ≤ w708367 * (w365380 * w362988) * Y * w819003 := by
    have : 0 ≤ w365380 * w362988 := le_trans w221876 hR
    positivity
  nlinarith

lemma w480432 {x w708367 R w819003 w365380 P Y a w396367 : ℝ} (hBc : 0 ≤ w708367) (w402961 : 0 ≤ w819003) (hY : 0 ≤ Y)
    (ha : 0 < a) (hP : 0 < P) (hd : 0 ≤ w396367) (w207605 : w365380 ≤ a) (hR : R = w365380 * P)
    (h : x ≤ w708367 * (R * w819003) * (w396367 * Y / (a * P))) :
    a * x ≤ w708367 * w396367 * w365380 * Y * w819003 ∧ x ≤ w708367 * w396367 * Y * w819003 := by
  have e : a * (w708367 * (w365380 * P * w819003) * (w396367 * Y / (a * P))) = w708367 * w396367 * w365380 * Y * w819003 := by
    field_simp
  rw [hR] at h
  have h1 : a * x ≤ w708367 * w396367 * w365380 * Y * w819003 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  refine ⟨h1, ?_⟩
  have h2 : w708367 * w396367 * w365380 * Y * w819003 ≤ a * (w708367 * w396367 * Y * w819003) := by
    have : 0 ≤ w708367 * w396367 * Y * w819003 := by positivity
    nlinarith
  have h3 : a * x ≤ a * (w708367 * w396367 * Y * w819003) := le_trans h1 h2
  exact le_of_mul_le_mul_left h3 ha

end w470676

namespace w470676

lemma v224196 (w758293 : w056826) (hS : w064238) {f : ℤ[X]} (hfd : f.natDegree = 2)
    (hD : f.discr ≠ 0) {α β : ℂ} (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    ‖α - β‖ ≤ 1 * w786390 f * w570589 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ 1 * w570589 f.leadingCoeff *
        min |(f.discr : ℝ)| (w570589 f.discr * √|(f.discr : ℝ)|) *
          w570589 (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have w671926 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hA1 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs w671926
  have hD1 : 1 ≤ |(f.discr : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have w344415 : √|(f.discr : ℝ)| ^ 2 = |(f.discr : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ √|(f.discr : ℝ)| := Real.sqrt_nonneg _
  have w599326 : √|(f.discr : ℝ)| ≤ |(f.discr : ℝ)| := by nlinarith
  have key : |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ √|(f.discr : ℝ)| := by
    by_cases w713276 : α = β
    · rw [w713276, sub_self, norm_zero, mul_zero]
      exact hs0
    · have h := congrArg norm (w215520 w758293 hfd ha hb w713276)
      simp only [norm_mul, norm_pow, Complex.norm_intCast] at h
      have : (|(f.leadingCoeff : ℝ)| * ‖α - β‖) ^ 2 = √|(f.discr : ℝ)| ^ 2 := by
        rw [mul_pow, ← h, w344415]
      exact le_of_eq ((pow_left_inj₀ (by positivity) hs0 two_ne_zero).mp this)
  have hx0 : 0 ≤ ‖α - β‖ := norm_nonneg _
  have hx : ‖α - β‖ ≤ √|(f.discr : ℝ)| := by nlinarith
  have hR : 1 ≤ w570589 (f.leadingCoeff * f.discr) ^ ε := Real.one_le_rpow (hS.1 _).1 hε.le
  have w207605 : 1 ≤ w570589 f.leadingCoeff := (hS.1 _).1
  have w288570 : 1 ≤ w570589 f.discr := (hS.1 _).1
  have hdb : w786390 f = min |(f.discr : ℝ)| (w570589 f.discr * √|(f.discr : ℝ)|) := by
    unfold w786390
    rw [hfd, Real.sqrt_eq_rpow]
    norm_num
  have hm : √|(f.discr : ℝ)| ≤ min |(f.discr : ℝ)| (w570589 f.discr * √|(f.discr : ℝ)|) :=
    le_min w599326 (by nlinarith)
  have hm0 := le_trans hs0 hm
  have w599816 : 1 ≤ w570589 f.leadingCoeff * w570589 (f.leadingCoeff * f.discr) ^ ε := by nlinarith
  rw [hdb]
  constructor
  · nlinarith
  · nlinarith

end w470676

theorem w470676 : w126034 := by
  intro w758293 hS hL hC d ε hε
  rcases lt_or_ge d 3 with hd | hd
  · by_cases w469865 : d = 2
    · subst w469865
      exact ⟨1, fun f hfd hD α hα β hβ => w470676.v224196 w758293 hS hfd hD hα hβ ε hε⟩
    · refine ⟨0, fun f hfd hD α hα β hβ => ?_⟩
      rw [w470676.w707525 (by omega) hα hβ]
      simp
  · obtain ⟨w708367, w807650, hBc⟩ := hC d ε hε
    refine ⟨w708367 * d, fun f hfd hD α hα β hβ => ?_⟩
    have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
    have w671926 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    have hP1 : (0 : ℝ) < (w470676.v804236 f.discr f.leadingCoeff : ℝ) := by
      exact_mod_cast w470676.w343682 _ _
    have w169846 : (0 : ℝ) < (w470676.v804236 f.leadingCoeff f.discr : ℝ) := by
      exact_mod_cast w470676.w343682 _ _
    have w072413 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast w671926)
    have r1 := hBc f (d * (d - 1))
      ((f.discr : ℚ) / (w470676.v804236 f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1))) hfd hD hN
      (div_ne_zero (by exact_mod_cast hD)
        (pow_ne_zero _ (by exact_mod_cast (w470676.w343682 _ _).ne')))
      (fun K _ _ γ w hγ =>
        w470676.w185057 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
      (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast w671926)))
      (fun K _ _ γ w hγ =>
        w470676.w148186 w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
    have w080042 := hBc f 1 ((d : ℚ) * f.discr /
        ((f.leadingCoeff : ℚ) * (w470676.v804236 f.leadingCoeff f.discr : ℚ))) hfd hD one_pos
      (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
        (mul_ne_zero (by exact_mod_cast w671926)
          (by exact_mod_cast (w470676.w343682 _ _).ne')))
      (fun K _ _ γ w hγ =>
        w470676.w558104 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have hS1 := hS.1
    have hR1 : 1 ≤ w570589 (f.leadingCoeff * f.discr) := (hS1 _).1
    have w924505 : w570589 (f.leadingCoeff * f.discr) ^ (1 + ε) =
        w570589 (f.leadingCoeff * f.discr) * w570589 (f.leadingCoeff * f.discr) ^ ε :=
      Real.rpow_one_add' (by linarith) (by linarith)
    have w402961 : 0 ≤ w570589 (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
    have hRA := w470676.w540595 w671926 hD
    have w542852 : w570589 (f.leadingCoeff * f.discr) =
        w570589 f.discr * w470676.v804236 f.discr f.leadingCoeff := by
      rw [mul_comm]
      exact w470676.w540595 hD w671926
    have w551013 : w570589 (f.leadingCoeff * f.discr) ≤ w570589 f.leadingCoeff * w570589 f.discr :=
      (hS1 _).2.2 _
    have w613579 : 1 ≤ w570589 f.discr := (hS1 _).1
    have w389991 : w570589 f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 w671926
    have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [w924505] at r1 r2 w080042
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 w080042
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
    rw [Nat.cast_one, inv_one, Real.rpow_one] at w080042
    have w354342 : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
    rw [w354342] at r1
    have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [← hsq] at r2
    have w747348 := w470676.w827313 w807650 w402961 (by linarith) (by positivity) hP1 w110546 w542852 r1
    have w583709 := w470676.w029163 w807650 w402961 (Real.sqrt_nonneg _) w072413 w110546 w551013
      (by linarith) r2
    obtain ⟨w462446, w810668⟩ := w470676.w480432 w807650 w402961 (abs_nonneg _) w072413 w169846
      (by linarith) w389991 hRA w080042
    unfold w786390
    rw [hfd]
    exact ⟨w470676.w274676 w810668 w747348, w470676.w274676 w462446 w583709⟩

end w439130.w705092.v746865
