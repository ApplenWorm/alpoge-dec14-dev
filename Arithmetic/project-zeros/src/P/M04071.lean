import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma w319204 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (I J J' : Ideal (𝓞 K))
    (a b a' b' : 𝓞 K) (u u' : Kˣ) (hI : I ≠ ⊥) (ha : a ≠ 0) (ha' : a' ≠ 0) (w941490 : ¬ J ≤ q)
    (w466467 : ¬ J' ≤ q) (h1 : Ideal.span {a} * I = Ideal.span {b} * J)
    (h2 : Ideal.span {a'} * I = Ideal.span {b'} * J') (hu : (u : K) * (a : K) = (b : K))
    (hu' : (u' : K) * (a' : K) = (b' : K)) :
    u⁻¹ * u' ∈ w507089.w836705.w186004 K q 0 := by
  obtain ⟨j, w138800, w602861⟩ := SetLike.not_le_iff_exists.mp w941490
  obtain ⟨j', w018972, w204905⟩ := SetLike.not_le_iff_exists.mp w466467
  have hb : b ≠ 0 := by
    rintro rfl
    have : Ideal.span {a} * I = ⊥ := by rw [h1, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have hb' : b' ≠ 0 := by
    rintro rfl
    have : Ideal.span {a'} * I = ⊥ := by rw [h2, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha' (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have m1 : b * j ∈ Ideal.span {a} * I := by
    rw [h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) w138800
  obtain ⟨i, w894497, hi⟩ := Ideal.mem_span_singleton_mul.mp m1
  have w066881 : a' * i ∈ Ideal.span {b'} * J' := by
    rw [← h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a') w894497
  obtain ⟨c, -, hc⟩ := Ideal.mem_span_singleton_mul.mp w066881
  have w894543 : b' * j' ∈ Ideal.span {a'} * I := by
    rw [h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b') w018972
  obtain ⟨i', w993422, hi'⟩ := Ideal.mem_span_singleton_mul.mp w894543
  have w258653 : a * i' ∈ Ideal.span {b} * J := by
    rw [← h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) w993422
  obtain ⟨d, -, hd⟩ := Ideal.mem_span_singleton_mul.mp w258653
  have e1 : b * a' * j = a * b' * c := by
    calc b * a' * j = a' * (b * j) := by ring
      _ = a' * (a * i) := by rw [hi]
      _ = a * (a' * i) := by ring
      _ = a * b' * c := by rw [← hc]; ring
  have e2 : a * b' * j' = b * a' * d := by
    calc a * b' * j' = a * (b' * j') := by ring
      _ = a * (a' * i') := by rw [hi']
      _ = a' * (a * i') := by ring
      _ = b * a' * d := by rw [← hd]; ring
  have w713276 : a * b * a' * b' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) ha') hb'
  have w694113 : j * j' = c * d := by
    apply mul_left_cancel₀ w713276
    calc a * b * a' * b' * (j * j') = (b * a' * j) * (a * b' * j') := by ring
      _ = (a * b' * c) * (b * a' * d) := by rw [e1, e2]
      _ = a * b * a' * b' * (c * d) := by ring
  have w877104 : d ∉ q := by
    intro w877104
    have : j * j' ∈ q := by rw [w694113]; exact Ideal.mul_mem_left q c w877104
    rcases hq.mem_or_mem this with h | h
    · exact w602861 h
    · exact w204905 h
  have hK : ((a : K) * b' * j') = (b : K) * a' * d := by
    have := congrArg (algebraMap (𝓞 K) K) e2
    simpa only [map_mul] using this
  have ha0 : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have w485610 : (a' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha'
  have key : (u' : K) * j' = (u : K) * d := by
    apply mul_left_cancel₀ (mul_ne_zero ha0 w485610)
    calc (a : K) * a' * ((u' : K) * j') = a * ((u' : K) * a') * j' := by ring
      _ = a * b' * j' := by rw [hu']
      _ = b * a' * d := hK
      _ = a * a' * ((u : K) * d) := by rw [← hu]; ring
  apply Subgroup.subset_closure
  refine ⟨d, j', w877104, w204905, ?_, by simp⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, key, ← mul_assoc,
    inv_mul_cancel₀ u.ne_zero, one_mul]

theorem w482423 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (w005232 : w507089.w836705.w853607 K (· ∈ S)) :
    ∃ ρ : Ideal (𝓞 K) → Kˣ ⧸ w306585 K n S k, w281100 K n S k ρ ∧
      ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → ρ (I * J) = ρ I * ρ J := by
  classical
  have w491395 : ∀ (a b : 𝓞 K), a ≠ 0 → b ≠ 0 → ∃ u : Kˣ, (u : K) * (a : K) = (b : K) := by
    intro a b ha hb
    refine ⟨Units.mk0 ((b : K) / a) (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hb)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)), ?_⟩
    rw [Units.val_mk0, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr ha)]
  have rep : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ (J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), J ≠ ⊥ ∧
      a ≠ 0 ∧ w831993 K S J ∧ Ideal.span {a} * I = Ideal.span {b} * J ∧
      (u : K) * (a : K) = (b : K) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, w513829, w477261, hsupp⟩ := w005232 I hI
    obtain ⟨u, hu⟩ := w491395 a b ha hb
    exact ⟨J, a, b, u, w513829, ha, hsupp, w477261, hu⟩
  let ρ : Ideal (𝓞 K) → Kˣ ⧸ w306585 K n S k := fun I =>
    if h : I ≠ ⊥ then QuotientGroup.mk (s := w306585 K n S k) (Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep I h))))) else 1
  have w712491 : w281100 K n S k ρ := by
    intro I J a b u hI w513829 ha hsupp w477261 hu
    simp only [ρ, ne_eq, hI, not_false_eq_true, dite_true]
    obtain ⟨-, ha₀, w821886, w669670, w407711⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep I hI))))
    rw [QuotientGroup.eq]
    apply le_sup_right (a := w223195 K n ⊔ w728110 K S k)
    rw [w507089.w836705.w066961, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨w765190, w569101⟩
    exact w319204 q w765190.isPrime I _ J _ _ a b _ u hI ha₀ ha
      (fun h => w569101 (w821886 q w765190 h)) (fun h => w569101 (hsupp q w765190 h)) w669670 w477261 w407711 hu
  refine ⟨ρ, w712491, ?_⟩
  intro I J hI w513829
  obtain ⟨J₁, a, b, u, hJ₁, ha, hs₁, w619229, hu⟩ := rep I hI
  obtain ⟨J₂, a', b', u', w328581, ha', hs₂, w239256, hu'⟩ := rep J w513829
  have hIJ : I * J ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hI h
    · exact w513829 h
  have w303204 : J₁ * J₂ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hJ₁ h
    · exact w328581 h
  have hsupp : w831993 K S (J₁ * J₂) := by
    intro Q hQ hle
    rcases hQ.isPrime.mul_le.mp hle with h | h
    · exact hs₁ Q hQ h
    · exact hs₂ Q hQ h
  have w477261 : Ideal.span {a * a'} * (I * J) = Ideal.span {b * b'} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {a} * Ideal.span {a'} * (I * J)
        = (Ideal.span {a} * I) * (Ideal.span {a'} * J) := by ring
      _ = (Ideal.span {b} * J₁) * (Ideal.span {b'} * J₂) := by rw [w619229, w239256]
      _ = Ideal.span {b} * Ideal.span {b'} * (J₁ * J₂) := by ring
  have w391890 : ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((b * b' : 𝓞 K) : K) := by
    calc ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((u : K) * a) * ((u' : K) * a') := by
          push_cast; ring
      _ = ((b * b' : 𝓞 K) : K) := by rw [hu, hu']; push_cast; ring
  rw [w712491 (I * J) (J₁ * J₂) (a * a') (b * b') (u * u') hIJ w303204 (mul_ne_zero ha ha') hsupp w477261
    w391890, w712491 I J₁ a b u hI hJ₁ ha hs₁ w619229 hu, w712491 J J₂ a' b' u' w513829 w328581 ha' hs₂ w239256 hu',
    QuotientGroup.mk_mul]

end

end v648205.w538264.w107924
