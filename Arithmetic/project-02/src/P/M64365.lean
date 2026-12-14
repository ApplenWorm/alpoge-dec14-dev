import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open w439130.V.w618655

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨w795580, hsum⟩, w579418⟩ := hx
  exact ⟨H, hH, ⟨w795580.trans h, hsum.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, w579418⟩

private lemma w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (b + 2))
  exact (h1.trans_le (hG.2 b)).le

private lemma w528295 {G : ℕ → ℕ} (hG : w767388 G) (s : ℕ) : G (G s) ≤ G^[99] s := by
  have w759487 : id ≤ G := w424165 hG
  exact Function.monotone_iterate_of_id_le w759487 (show 2 ≤ 99 by norm_num) s

private lemma w986187 {K : Type} [Field K] {a b : K} {w : ℤ} (hw : 0 < w) (h : a ^ w = b) (hb : b ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  exact hb (h ▸ zero_zpow w hw.ne')

private lemma w415259 {K : Type} [Field K] (O : ValuationSubring K) {a c : K} {w : ℤ} (hw : 0 ≤ w)
    (h : O.valuation a ≤ O.valuation c) : O.valuation (a ^ w) ≤ O.valuation (c ^ w) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  simp only [zpow_natCast, map_pow]
  exact pow_le_pow_left' h k

namespace System
variable (Q : System) {n : ℕ} (X : w523590 n)

private lemma w080730 {Γ : Type} [LinearOrder Γ] (v : X.K → Γ) (s : ℕ) (z : Fin Q.r × (Fin Q.N → X.K))
    (hw : ∀ p ∈ Q.w739387, 0 < Q.wt p) (w713276 : ∃ p ∈ Q.w739387, z.2 p ≠ 0)
    (w432456 : ∀ p ∈ Q.w739387, ∃ a, w854558 s X.τ a ∧ a ^ Q.wt p = z.2 p) :
    ∃ m : X.K, m ≠ 0 ∧ w854558 s X.τ m ∧ (∃ p ∈ Q.w739387, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.w739387, z.2 p = 0 ∨ ∃ a', w854558 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m := by
  classical
  choose! w022064 w098450 using w432456
  set S := Q.w739387.filter fun p => z.2 p ≠ 0
  have w901280 : S.Nonempty := by
    obtain ⟨p, hp, hz⟩ := w713276
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hz⟩⟩
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image (fun p => v (w022064 p)) w901280
  obtain ⟨w536389, w917650⟩ := Finset.mem_filter.1 hp₁
  refine ⟨w022064 p₁, w986187 (hw p₁ w536389) (w098450 p₁ w536389).2 w917650, (w098450 p₁ w536389).1,
    ⟨p₁, w536389, (w098450 p₁ w536389).2⟩, fun p hp => ?_⟩
  by_cases hz : z.2 p = 0
  · exact Or.inl hz
  · exact Or.inr ⟨w022064 p, (w098450 p hp).1, (w098450 p hp).2, hmax p (Finset.mem_filter.2 ⟨hp, hz⟩)⟩

end System

theorem w278470 : w795334 := by
  classical
  intro G G' w922230 w080602 s n Q X x Γ _ v hQ hR
  obtain ⟨_, w935465, ⟨w462405, -, hcard, -, -⟩, w694793⟩ := hR
  have hw : ∀ p ∈ Q.w739387, 0 < Q.wt p := hQ.weights.2.2
  have w290885 := hQ.point X.K x w462405
  have hM : ∀ z ∈ Q.w382262 x, ∃ m : X.K, m ≠ 0 ∧ w854558 s X.τ m ∧ (∃ p ∈ Q.w739387, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.w739387, z.2 p = 0 ∨ ∃ a', w854558 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m :=
    fun z hz => Q.w080730 X v s z hw (w290885.2.2.1 z hz) (w694793 z hz).2
  choose! M w966373 w180726 w029116 w057181 using hM
  have hfin : (Q.w382262 x).Finite := Set.finite_of_encard_le_coe hcard
  set T := hfin.toFinset
  have w172530 : T.Nonempty := ⟨(Q.base, x), hfin.mem_toFinset.2 w290885.1⟩
  obtain ⟨z₀, w222103, w159613⟩ := T.exists_min_image (fun z => v (M z)) w172530
  have hz₀ : z₀ ∈ Q.w382262 x := hfin.mem_toFinset.1 w222103
  have hTcard : T.card ≤ s := by
    have := hfin.encard_eq_coe_toFinset_card ▸ hcard
    exact_mod_cast this
  let c : Fin T.card → X.K := fun i => M (T.equivFin.symm i).1
  have w395796 : ∀ i, (T.equivFin.symm i).1 ∈ Q.w382262 x := fun i => hfin.mem_toFinset.1 (T.equivFin.symm i).2
  let E : w198150 := { K := X.K, τ := Fin n, y := X.τ, indep := w935465.1 }
  have w633919 : G (G s) ≤ G' s := (w528295 w922230.1 s).trans (w922230.2 s)
  have hsG : s ≤ G' s := (w424165 w922230.1 s).trans ((w424165 w922230.1 (G s)).trans w633919)
  refine ⟨M z₀, T.card, c, w966373 z₀ hz₀, w180726 z₀ hz₀, ⟨hTcard, fun i => w180726 _ (w395796 i)⟩,
    ⟨hTcard.trans hsG, fun i => ?_⟩, fun i => ⟨w966373 _ (w395796 i), w159613 _ (T.equivFin.symm i).2⟩, ?_,
    z₀, hz₀, w057181 z₀ hz₀⟩
  ·
    have w081924 := w080602.1 E
    have hinv : w854558 (G s) X.τ (c i)⁻¹ := (w081924 s (c i) (c i) (w180726 _ (w395796 i)) (w180726 _ (w395796 i))).2.2.2.1
    have ha : w854558 (G s) X.τ (M z₀) := w968506 (w424165 w922230.1 s) (w180726 z₀ hz₀)
    have hmul := (w081924 (G s) (M z₀) (c i)⁻¹ ha hinv).2.1
    show w854558 (G' s) X.τ (M z₀ / c i)
    rw [div_eq_mul_inv]
    exact w968506 w633919 hmul
  ·
    intro O hO z hz
    obtain ⟨p, hp, hpz⟩ := w029116 z hz
    refine ⟨p, hp, ?_⟩
    set i := T.equivFin ⟨z, hfin.mem_toFinset.2 hz⟩
    have hci : c i = M z := by simp [c, i]
    have hq : O.valuation (M z₀ / M z) ≤ 1 := hci ▸ O.valuation_le_one ⟨M z₀ / c i, hO.2 i⟩
    have w229801 : O.valuation (M z) ≠ 0 := by simpa using w966373 z hz
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 w229801)] at hq
    rw [← hpz]
    exact w415259 O (hw p hp).le hq

end w439130.w705092.Cone
