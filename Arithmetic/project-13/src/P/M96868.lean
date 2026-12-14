import P.M97681
import P.M57072
import P.M29504
import P.M63793
import P.M13919
import P.M49718
import P.M90945
import P.M39103
import P.M15500
import P.M36104
import P.M29457
import P.M66383
import P.M22257
import P.M03798
import P.M02773
import P.M80423
import P.M70324
import P.M46165
import P.M49471
import P.M14987
import P.M83887
import P.M38549
import P.M70031
import P.M27772
import P.M54816
import P.M10909
import P.M09889
import P.M41342

noncomputable section
namespace w439130.w906888
open NumberField MvPolynomial

private theorem w814334 {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (w713276 : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have w477261 : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have w299284 : t ∉ I := fun h ↦ ht (hIM h)
  have w315615 : π ∉ I := by
    intro h
    refine w713276 (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left w299284
  have w998494 : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (w998494 i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := w477261 π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have w564365 : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, w564365, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have w868156 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right w315615
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! w264725
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (w264725 i)
    exact ht (by simpa using M.add_mem (hIM w868156) hs)
  have w163131 : g j ∉ I := by
    intro w249795
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ w249795) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact w315615 h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with w513829
  have w039821 : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [w513829, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have w342257 : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := w477261 P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (w039821 i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have w759487 : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [w759487]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (w039821 i)))
      exact (hI.mem_or_mem this).resolve_right w163131
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have w936655 : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, w715299⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv w342257
    have w430188 : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * w715299 - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [w430188]
    exact add_mem (Submodule.smul_mem_smul (w998494 j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', w830572, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N w936655 hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' w830572
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0

private theorem w787254 {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, w790510⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply w790510
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := SetLike.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm

private theorem w335946 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    v080867 s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [v080867, w733528, map_sum, map_prod]

theorem w068960 : w064096 := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with w121837
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (w335946 s c).symm.trans hc⟩
  have hrel : v064536 s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have w271331 : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at w271331
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 w271331)
  have w713276 : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have w441061 : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, w780477⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq w780477
  obtain ⟨π, hπ, a, ha, hloc⟩ := w787254 hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine w814334 hM hle w713276 g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩

end w439130.w906888

end

namespace w439130.w906888

open Finset

private lemma w225556 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ w891010 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [w891010, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma w027250 {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma w299854 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def w854321 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma w650392 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ w891010 r m)
    (hν : ν ∈ w891010 r m) (h : w900437 i₁ i₂ ν μ) : w854321 m i₁ i₂ ν < w854321 m i₁ i₂ μ := by
  have hμm := (w225556.1 hμ).2
  have w329500 := (w225556.1 hν).2
  have hμ₁ := w027250 μ i₁
  have hμ₂ := w027250 μ i₂
  have hν₁ := w027250 ν i₁
  have hν₂ := w027250 ν i₂
  unfold w854321
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact w299854 (w299854 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact w299854 (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def w531304 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma w219262 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    w531304 i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [w531304, Finsupp.equivMapDomain_apply]

private lemma w096194 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (w531304 i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, w219262]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma w649409 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    w531304 i₁ i₂ (w531304 i₁ i₂ μ) = μ := by
  ext j
  simp [w219262]

private def w251991 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma w842693 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ w251991 r k ↔ μ.degree ≤ k := by
  simp only [w251991, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma w445345 (r k : ℕ) : (w251991 r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : w251991 r 0 ⊆ {0} := by
      intro μ hμ
      rw [w842693, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : w251991 r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ w251991 r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [w842693] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, w842693.2 hk⟩, by simp⟩
      · have w713276 : ∃ i, μ i ≠ 0 := by
          by_contra w264725
          simp only [not_exists, not_not] at w264725
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => w264725 i] at hk
          omega
        obtain ⟨i, hi⟩ := w713276
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have w081924 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have w795580 : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← w081924]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ w251991 r k := w842693.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using w081924
    calc (w251991 r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (w251991 r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma w263545 {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem w484591 : w566316 := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := w891010 r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have w195095 : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => w854321 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have w036682 : w854321 m i₁ i₂ μ = w854321 m i₁ i₂ ν := by
        rcases lt_trichotomy (w854321 m i₁ i₂ μ) (w854321 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (w299854 hlt (w195095 μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (w299854 hgt (w195095 ν hν)))
      have hc : code μ = code ν := by
        simp only [w036682] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact w299854 (w650392 hμ hν h) (w195095 ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (w531304 i₁ i₂) (w531304 i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [w225556, w096194]
      exact w225556.1 hμ
    · intro μ hμ
      rw [w225556, w096194]
      exact w225556.1 hμ
    · intro μ _
      exact w649409 i₁ i₂ μ
    · intro μ _
      exact w649409 i₁ i₂ μ
    · intro μ _
      rw [w096194, w219262, Equiv.swap_apply_right]
  · calc (w891010 r m).card ≤ (w251991 r m).card := by
          refine card_le_card fun μ hμ => w842693.2 ?_
          exact (w225556.1 hμ).2.le
      _ ≤ (r + 1) ^ m := w445345 r m
  · have hsub : (w891010 r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨w421773, w795580⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (w263545 w795580).symm⟩
      rw [mem_Ico, ← w795580]
      exact w225556.1 w421773
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem w722495 : w566316 := w484591

end w439130.w906888

namespace w439130.w906888

theorem w301630 : w356907 where
  code := w462127
  w611455 := w941314 w859338 w131070 w060816
      w633371 (w173062 w462323)
  denominator := w037256
  finite := w724959
  infinite := w659708
  kernel := w740052
  w215121 := w350103
  w297015 := w423952
  extend := w045822
  value := w122860
  generators := w696762
  w023846 := w627119 w875881 w253439
      w782330
  conductor := w606985
  maximal := w924042
  w031737 := w068960
  power := w497294
  symbol := w141795
  w152118 := w030188
  w324956 := w678791
  w264994 := w806020
  normal := w364164
  inverse := w176430
  parameter := w602740
  small := w982355
  monomial := w130261
  shift := w213395
  order := w722495
  flag := w520628
  w721609 := w244967
  presentation := w510090
  data := w364831

theorem w639775 : w894115 := w770122 w301630

end w439130.w906888
