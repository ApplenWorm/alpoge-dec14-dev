import Mathlib
import P.M33870
import P.M96595
import P.M27301
import P.M78815
import P.M03399
import P.M21565
import P.M13813
import P.M01647
import P.M58448

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma w034914 {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) (a b : G) : a * b = b * a := by
  have := w154471 ψ hψ
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm a b

private lemma w481966 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {g : Gal(M/K)} {ζ : 𝓞 M} {e : ℕ} (h : g • ζ = ζ ^ e) (k : ℕ) :
    (g ^ k) • ζ = ζ ^ (e ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, h, smul_pow', ih, ← pow_mul, pow_succ]

private lemma w540981 {R : Type} [CommRing R] {ζ : R} {Q a b : ℕ}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (h : ζ ^ a = ζ ^ b) : a ≡ b [MOD Q] := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq.1 h

private lemma w091006 {G : Type} [Monoid G] {y : G} {n k l : ℕ} (hn : 0 < n)
    (h : y ^ n = 1) (w794563 : k ≡ l [MOD n]) : y ^ k = y ^ l := by
  have hfin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  exact hfin.pow_eq_pow_iff_modEq.2 (w794563.of_dvd (orderOf_dvd_of_pow_eq_one h))

private lemma w411799 {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) : 2 ≤ Ideal.absNorm p := by
  have hbot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hbot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

private lemma w832818 {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) {Q : ℕ} (hQ : Q.Prime) (hlt : Ideal.absNorm p < Q) : (Q : 𝓞 K) ∉ p := by
  intro h
  have h2 := w411799 hp
  have hnd : ¬ Q ∣ Ideal.absNorm p := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc : Nat.Coprime Q (Ideal.absNorm p) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hnd
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one, ← hxy]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem p))

private lemma w644845 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {Q : ℕ} {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (g : Gal(M/K)) :
    ∃ e : ℕ, g • ζ = ζ ^ e := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, hi.symm⟩

private lemma w344123 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (hab : ∀ a b : Gal(L/K), a * b = b * a) {Q₁ Q₂ : ℕ}
    {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁) (hζ₂ : IsPrimitiveRoot ζ₂ Q₂) (hQ₁ : 0 < Q₁)
    (hQ₂ : 0 < Q₂)
    (w363334 : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (a b : Gal(M/K)) : a * b = b * a := by
  have hz : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → 0 < Q →
      ((b * a)⁻¹ * (a * b)) • ζ = ζ := by
    intro Q ζ hζ hQ
    obtain ⟨e, he⟩ := w644845 (K := K) hζ hQ a
    obtain ⟨f, hf⟩ := w644845 (K := K) hζ hQ b
    have hc : (a * b) • ζ = (b * a) • ζ := by
      rw [mul_smul, mul_smul, hf, he, smul_pow', smul_pow', he, hf, ← pow_mul, ← pow_mul, mul_comm e f]
    rw [mul_smul, hc, inv_smul_smul]
  have hr : AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, hab (AlgEquiv.restrictNormalHom L a), inv_mul_cancel]
  have hL : ∀ x : L, ((b * a)⁻¹ * (a * b)) (algebraMap L M x) = algebraMap L M x := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes]
    change algebraMap L M ((AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b))) x) = _
    rw [hr, AlgEquiv.one_apply]
  exact (inv_mul_eq_one.1 (w363334 _ hL (hz hζ₁ hQ₁) (hz hζ₂ hQ₂))).symm

open v043024 in
private lemma w666420 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) {n : ℕ} (hcard : Nat.card (w471688 K L m) = n)
    (hn : 0 < n) (x : w471688 K L m) : x ^ n = 1 := by
  have : Finite (w471688 K L m) := Nat.finite_of_card_ne_zero (by omega)
  have := w590937 K L m
  have hfin : ∀ y : w471688 K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (fun k => y ^ k)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      have h' : y ^ i * y ^ (j - i) = y ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h.symm
      exact mul_left_cancel h'
    · refine ⟨i - j, by omega, ?_⟩
      have h' : y ^ j * y ^ (i - j) = y ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h
      exact mul_left_cancel h'
  have hbij : Function.Bijective (fun u : (w471688 K L m)ˣ => (u : w471688 K L m)) :=
    ⟨fun u v h => Units.ext h, fun y => ⟨(hfin y).isUnit.unit, (hfin y).isUnit.unit_spec⟩⟩
  have hc := Nat.card_eq_of_bijective _ hbij
  have hu := pow_card_eq_one' (x := (hfin x).isUnit.unit)
  rw [hc, hcard] at hu
  have hu' := congrArg Units.val hu
  rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hu'

open v043024 in
private lemma w585679 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)} (x y : w204011 K m) :
    w139705 K L m x.1 y.1 ↔ (x : w471688 K L m) = y :=
  (Con.eq (w379686 K L m)).symm

private lemma w710982 {M : Type} [Monoid M] (c : Con M) (x : M) (k : ℕ) :
    ((x ^ k : M) : c.Quotient) = (x : c.Quotient) ^ k :=
  map_pow c.mk' x k

theorem w494428 (hH : w632576) (h₁ : w603684) (h₂ : w854414)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (w919261 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K L p → m ≤ p)
    (hidx : w618426 K L m = Module.finrank K L) {p q₀ : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hq₀ : q₀.IsMaximal) (w527694 : IsCoprime p m) (w017249 : IsCoprime q₀ m)
    (hgen : orderOf (v254319 K L q₀) = Module.finrank K L) (a : ℕ)
    (ha : v254319 K L p = v254319 K L q₀ ^ a) : w139705 K L m p (q₀ ^ a) := by
  classical
  have w539827 : ∀ a b : Gal(L/K), a * b = b * a := w034914 ψ hψ
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have hN₀ := w411799 hq₀
  have w291740 := w411799 hp
  obtain ⟨Q₁, hQ₁, w635041, w292944, j₁, -, hj₁⟩ := w407007 hN₀ hn
    (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2))
  obtain ⟨Q₂, hQ₂, w288959, w347359, j₂, -, hj₂⟩ := w407007 w291740 hn
    (max (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2)) Q₁)
  simp only [max_lt_iff] at w635041 w288959
  obtain ⟨⟨hd₁, w178941⟩, hp₁, w745319⟩ := w635041
  obtain ⟨⟨⟨hd₂, w855827⟩, hp₂, w169436⟩, h12⟩ := w288959
  have hdisc : ∀ {Q : ℕ}, (NumberField.discr L).natAbs < Q → ¬ (Q : ℤ) ∣ NumberField.discr L := by
    intro Q hQ hdvd
    have h1 : Q ∣ (NumberField.discr L).natAbs := by simpa using Int.natAbs_dvd_natAbs.2 hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero L)) h1
    omega
  have w361153 := w832818 hp hQ₁ hp₁
  have w706870 := w832818 hp hQ₂ hp₂
  have w537007 := w832818 hq₀ hQ₁ w178941
  have w469196 := w832818 hq₀ hQ₂ w855827
  obtain ⟨M, _, _, _, _, _, _, ζ₁, ζ₂, hζ₁, hζ₂, w363334, w471779⟩ :=
    w167604 (K := K) (L := L) hQ₁ hQ₂
  have w446019 := w344123 w539827 hζ₁ hζ₂ hQ₁.pos hQ₂.pos w363334
  obtain ⟨g, w977443, hg₁, hg₂⟩ := w504811 hζ₁ hζ₂ w363334 hQ₁ hQ₂ (by omega)
    (hdisc hd₁) (hdisc hd₂) (v254319 K L q₀ ^ a) (Ideal.absNorm q₀ ^ a) (Ideal.absNorm p)
    (fun h => w292944 (hQ₁.dvd_of_dvd_pow h)) w347359
  have w038899 : ((Q₁ * Q₂ : ℕ) : 𝓞 K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.mul_ne_zero hQ₁.ne_zero hQ₂.ne_zero
  have w197232 : m * Ideal.span {((Q₁ * Q₂ : ℕ) : 𝓞 K)} ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.1 h with h | h
    · exact hm h
    · exact w038899 (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨q, hq, w252697, w318288, u, hu, hfq⟩ := w579633 w446019 g w197232
  rw [Ideal.isCoprime_iff_sup_eq] at w252697
  have hqm : IsCoprime q m := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← w252697]
    exact sup_le_sup_left Ideal.mul_le_left _
  have w071167 : ∀ {Q : ℕ}, Q ∣ Q₁ * Q₂ → (Q : 𝓞 K) ∉ q := by
    intro Q hQ h
    apply hq.ne_top
    rw [eq_top_iff, ← w252697]
    refine sup_le le_rfl (le_trans Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := hQ
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  have w571554 : (Q₁ : 𝓞 K) ∉ q := w071167 (dvd_mul_right _ _)
  have w845751 : (Q₂ : 𝓞 K) ∉ q := w071167 (dvd_mul_left _ _)
  have w017274 : ¬ w988379 K L q := by
    intro h
    apply hq.ne_top
    have h' := w919261 q hq h
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 h'] at hqm
    exact hqm
  obtain ⟨P, w044968, w457723⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q
  have w158248 : P.under (𝓞 K) = q := w457723.over.symm
  have w630093 : IsArithFrobAt (𝓞 K) (v254319 K M q) P := w015166 w446019 hq w318288 P w158248
  have w023143 : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → (Q : 𝓞 K) ∉ q →
      v254319 K M q • ζ = ζ ^ Ideal.absNorm q := by
    intro Q ζ hζ hQ
    have hd : (Q : 𝓞 M) ∉ P := by
      intro h
      apply hQ
      rw [Ideal.mem_of_liesOver (P := P) (p := q)]
      simpa using h
    have := w151570 (v254319 K M q) P w630093 hζ.pow_eq_one hd
    rwa [w158248] at this
  have hres : ∀ (h : Gal(M/K)) (k : ℕ), (h ^ k).restrictNormal L = (h.restrictNormal L) ^ k :=
    fun h k => map_pow (AlgEquiv.restrictNormalHom L) h k
  have w994328 : v254319 K L q = v254319 K L q₀ ^ (a * u) := by
    have h1 := w923181 (F := L) P (v254319 K M q) w630093
    have w563765 : (P.under (𝓞 L)).under (𝓞 K) = q := by rw [Ideal.under_under, w158248]
    have h2 := w135951 w539827 (P.under (𝓞 L))
      (w715210 w017274 _ w563765) _ h1
    rw [w563765] at h2
    rw [h2, hfq, hres, w977443, ← pow_mul]
  have w193317 : Ideal.absNorm q ≡ Ideal.absNorm q₀ ^ (a * u) [MOD Q₁] := by
    have e : ζ₁ ^ Ideal.absNorm q = ζ₁ ^ ((Ideal.absNorm q₀ ^ a) ^ u) := by
      rw [← w023143 hζ₁ w571554, hfq, w481966 hg₁ u]
    rw [pow_mul]
    exact w540981 hζ₁ hQ₁.pos e
  have w716804 : Ideal.absNorm q ≡ Ideal.absNorm p ^ u [MOD Q₂] := by
    have e : ζ₂ ^ Ideal.absNorm q = ζ₂ ^ (Ideal.absNorm p ^ u) := by
      rw [← w023143 hζ₂ w845751, hfq, w481966 hg₂ u]
    exact w540981 hζ₂ hQ₂.pos e
  have w899510 : w139705 K L m q (q₀ ^ (a * u)) := by
    obtain ⟨L₁, _, _, _, _, _, _, ξ₁, w665027, hf₁, hu₁⟩ :=
      w095519 (K := K) (L := L) hQ₁
    refine w262430 hH h₁ h₂ ψ hψ hQ₁ (by omega) w665027 hf₁ hu₁ m hm w919261 hq hq₀ hqm
      w017249 w571554 w537007 (a * u) w994328 ?_ ?_
    · rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 w193317
    · rw [hgen, hj₁]
      exact Dvd.intro _ rfl
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u * u' ≡ 1 [MOD orderOf g] := by
    by_cases hr1 : 1 < orderOf g
    · obtain ⟨u', -, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hr1
      exact ⟨u', by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hr1]⟩
    · have h1 : orderOf g = 1 := by omega
      exact ⟨0, by rw [h1]; exact Nat.modEq_one⟩
  have w634888 : orderOf (v254319 K L q₀ ^ a) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← w977443, ← hres, pow_orderOf_eq_one]
    exact map_one (AlgEquiv.restrictNormalHom L)
  have key : (v254319 K L q₀ ^ a) ^ (u * u') = v254319 K L q₀ ^ a := by
    have e := pow_mod_orderOf (v254319 K L q₀ ^ a) (u * u')
    rw [show u * u' % orderOf (v254319 K L q₀ ^ a) = 1 % orderOf (v254319 K L q₀ ^ a) from
      hu'.of_dvd w634888, pow_mod_orderOf, pow_one] at e
    exact e.symm
  have w873795 : v254319 K L p = v254319 K L q ^ u' := by
    rw [ha, w994328, ← pow_mul, mul_assoc, pow_mul, key]
  have hx : ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ orderOf g = 1 := by
    have e : ζ₂ ^ (Ideal.absNorm p ^ orderOf g) = ζ₂ ^ 1 := by
      rw [← w481966 hg₂, pow_orderOf_eq_one, one_smul, pow_one]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (w540981 hζ₂ hQ₂.pos e)
    rwa [Nat.cast_pow, Nat.cast_one] at this
  have w224943 := orderOf_dvd_of_pow_eq_one hx
  have w854262 : ((Ideal.absNorm q : ℕ) : ZMod Q₂) = ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ u := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 w716804
  have w561995 : w139705 K L m p (q ^ u') := by
    obtain ⟨L₂, _, _, _, _, _, _, ξ₂, w865909, hf₂, hu₂⟩ :=
      w095519 (K := K) (L := L) hQ₂
    refine w262430 hH h₁ h₂ ψ hψ hQ₂ (by omega) w865909 hf₂ hu₂ m hm w919261 hp hq w527694 hqm
      w706870 w845751 u' w873795 ?_ ?_
    · rw [w854262, ← pow_mul]
      have e := pow_mod_orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) (u * u')
      rw [show u * u' % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) =
        1 % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) from hu'.of_dvd w224943, pow_mod_orderOf,
        pow_one] at e
      exact e
    · rw [w854262, w994328]
      refine (orderOf_pow_dvd _).trans ?_
      rw [hgen]
      refine (Dvd.intro _ hj₂.symm).trans ?_
      have w734129 : Nat.Coprime (orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂)) u :=
        Nat.Coprime.coprime_dvd_left w224943 hu.symm
      apply w734129.dvd_of_dvd_mul_left
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
  have hcard : Nat.card (v043024.w471688 K L m) = Module.finrank K L :=
    (v043024.w619487 K L m).trans hidx
  have w011386 : ∀ {I : Ideal (𝓞 K)}, I.IsMaximal → IsCoprime I m →
      I ∈ v043024.w204011 K m :=
    fun hI hIm => ⟨Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K), hIm⟩
  let X₀ : v043024.w204011 K m := ⟨q₀, w011386 hq₀ w017249⟩
  let w257088 : v043024.w204011 K m := ⟨q, w011386 hq hqm⟩
  let w161148 : v043024.w204011 K m := ⟨p, w011386 hp w527694⟩
  have e₁ : (w257088 : v043024.w471688 K L m) = (X₀ : v043024.w471688 K L m) ^ (a * u) := by
    rw [← w710982]
    exact (w585679 w257088 (X₀ ^ (a * u))).1 w899510
  have e₂ : (w161148 : v043024.w471688 K L m) = (w257088 : v043024.w471688 K L m) ^ u' := by
    rw [← w710982]
    exact (w585679 w161148 (w257088 ^ u')).1 w561995
  have w685335 : a * (u * u') ≡ a [MOD Module.finrank K L] := by
    rw [← hgen, ← pow_eq_pow_iff_modEq, pow_mul, key]
  have e₃ : (X₀ : v043024.w471688 K L m) ^ (a * (u * u')) = (X₀ : v043024.w471688 K L m) ^ a :=
    w091006 hn (w666420 m hcard hn _) w685335
  have e₄ : (w161148 : v043024.w471688 K L m) =
      ((X₀ ^ a : v043024.w204011 K m) : v043024.w471688 K L m) := by
    rw [w710982, e₂, e₁, ← pow_mul, mul_assoc, e₃]
  exact (w585679 w161148 (X₀ ^ a)).2 e₄

end

end w507089

end v648205
