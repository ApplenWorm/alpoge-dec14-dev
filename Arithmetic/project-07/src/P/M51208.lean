module
public import P.M63776
public import P.M67231
public import P.M98464
public import P.M35996
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328
open w439130.V.w618655 w439130.V.v651840 w439130.V.v651840.v155653 w439130.V.w850248 MvPolynomial w450958
open Fintype (card)

namespace w349211

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

variable {G : ℕ → ℕ} {E : w198150} {g : ℕ}

theorem w037179 (hG : w767388 G) {i j : ℕ} {x : E.K} (hx : w854558 (G^[i] g) E.y x) (hij : i ≤ j) :
    w854558 (G^[j] g) E.y x :=
  w968506 (hG.w324033 hij le_rfl) hx

theorem w704199 (hA : v074912.w353828 G) {i : ℕ} {a b : E.K} (ha : w854558 (G^[i] g) E.y a)
    (hb : w854558 (G^[i] g) E.y b) : w854558 (G^[i + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

theorem w838423 (hA : v074912.w353828 G) {i : ℕ} {a b : E.K} (ha : w854558 (G^[i] g) E.y a)
    (hb : w854558 (G^[i] g) E.y b) : w854558 (G^[i + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

theorem w745277 (hA : v074912.w353828 G) {i : ℕ} {a : E.K} (ha : w854558 (G^[i] g) E.y a) :
    w854558 (G^[i + 1] g) E.y (-a) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.1

theorem w507282 (hA : v074912.w353828 G) {i : ℕ} {a : E.K} (ha : w854558 (G^[i] g) E.y a) :
    w854558 (G^[i + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

theorem w736259 (hG : w767388 G) (hA : v074912.w353828 G) {i : ℕ} {a b : E.K} (ha : w854558 (G^[i] g) E.y a)
    (hb : w854558 (G^[i] g) E.y b) : w854558 (G^[i + 2] g) E.y (a - b) := by
  rw [sub_eq_add_neg]
  exact w704199 hA (w037179 hG ha (Nat.le_succ i)) (w745277 hA hb)

theorem w396815 (hG : w767388 G) (hA : v074912.w353828 G) {i : ℕ} {a b : E.K} (ha : w854558 (G^[i] g) E.y a)
    (hb : w854558 (G^[i] g) E.y b) : w854558 (G^[i + 2] g) E.y (a / b) := by
  rw [div_eq_mul_inv]
  exact w838423 hA (w037179 hG ha (Nat.le_succ i)) (w507282 hA hb)

theorem w719300 {K : Type} [Field K] (u : K) (m : ℤ) : u ^ m = u ^ m.toNat / u ^ (-m).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 : (-m).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have h1 : m.toNat = 0 := by omega
    rw [h1, pow_zero, one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem w572116 {K : Type} [CommMonoid K] (R : Finset K) (e : K → ℕ) (h : K → K) :
    ((R.val.bind fun β => Multiset.replicate (e β) β).map h).prod = ∏ β ∈ R, h β ^ e β := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem w220019 {K : Type} (R : Finset K) (e : K → ℕ) (B : ℕ) (he : ∀ β ∈ R, e β ≤ B) :
    Multiset.card (R.val.bind fun β => Multiset.replicate (e β) β) ≤ R.card * B := by
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [← Finset.sum_eq_multiset_sum]
  simpa using Finset.sum_le_card_nsmul R e B he

theorem w990087 {K : Type} {R : Finset K} {e : K → ℕ} {β : K}
    (h : β ∈ R.val.bind fun β => Multiset.replicate (e β) β) : β ∈ R := by
  obtain ⟨γ, hγ, hβ⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate hβ]
  exact hγ

theorem w180339 (hG : w767388 G) (w890316 : v074912.v801307 G) {i : ℕ} (hi : 3 ≤ i) (a : E.K) (w : E.K → E.K)
    (R : Finset E.K) (n : E.K → ℤ) (ha : w854558 (G^[i] g) E.y a) (h1 : w854558 (G^[i] g) E.y 1)
    (hw : ∀ β ∈ R, w854558 (G^[i] g) E.y (w β) ∧ w β ≠ 0) (hR : R.card ≤ G g)
    (hn : ∀ β ∈ R, (n β).natAbs ≤ G g) :
    w854558 (G^[i + 1] g) E.y (a * (∏ β ∈ R, w β ^ (n β).toNat) / ∏ β ∈ R, w β ^ (-n β).toNat) := by
  classical
  let W : Option E.K → E.K := fun o => o.elim a fun z => if z ∈ R then w z else 1
  have hW : ∀ l, w854558 (G^[i] g) E.y (W l) := by
    rintro (_ | z)
    · exact ha
    · by_cases hz : z ∈ R
      · simpa [W, hz] using (hw z hz).1
      · simpa [W, hz] using h1
  have w073579 : R.card * G g ≤ G^[2] g := hG.v904578 (i := 1) hR le_rfl
  have w728137 : ∀ e : E.K → ℕ, (∀ β ∈ R, e β ≤ G g) →
      v992012 (G^[2] g) (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) := by
    intro e he
    refine w586498 w073579 (w524220 R _ fun β hβ => w586498 ?_ (w266155 (w721313 (some β)) (e β)))
    simpa using he β hβ
  have hpos : ∀ β ∈ R, (n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have hneg : ∀ β ∈ R, (-n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have h3 : 1 + G^[2] g ≤ G^[i] g := by
    have h2 : 1 ≤ G^[2] g := by have := hG.w877084 2 g; omega
    exact (hG.v707039 h2 le_rfl).trans (hG.w324033 hi le_rfl)
  have hnum : v992012 (G^[i] g) (X none * ∏ β ∈ R, X (some β) ^ (n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    w586498 h3 (w248387 (w721313 none) (w728137 _ hpos))
  have hden : v992012 (G^[i] g) (∏ β ∈ R, X (some β) ^ (-n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    w586498 ((Nat.le_add_left _ 1).trans h3) (w728137 _ hneg)
  have w567160 : ∏ β ∈ R, w β ^ (-n β).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ => pow_ne_zero _ (hw β hβ).2
  have w638893 : ∀ (e : E.K → ℕ), aeval W (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) =
      ∏ β ∈ R, w β ^ e β := by
    intro e
    rw [map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    simp [W, hβ]
  rw [Function.iterate_succ_apply']
  refine (w890316 E (G^[i] g) (Option E.K)).1 W _ hW ⟨_, _, hnum, hden, ?_, ?_⟩
  · rw [w638893]
    exact w567160
  · rw [w638893, map_mul, w638893, aeval_X]
    simp only [W, Option.elim]
    field_simp

section Valuation
variable {M : Type} [Field M] {O : ValuationSubring M} {x a₀ : M}

theorem w103101 (s : Multiset M)
    (w752278 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n ≤ Multiset.card s, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (w975961 O x a₀ 1)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hns, hn⟩ := ih fun c hc => w752278 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn, Multiset.card_cons]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, hns.trans (Nat.le_succ _), ?_⟩
      rw [w126051 h, w320711 h]
      ac_rfl
    · refine ⟨n + 1, Nat.succ_le_succ hns, ?_⟩
      rw [w694461 h, w176062 (w752278 a (Multiset.mem_cons_self a s)) h, map_one,
        one_mul, pow_succ]
      ac_rfl

end Valuation

theorem w993018 {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m B : ℕ} (hδ : δ ≠ 0)
    (hn : n ≤ B) (hm : m ≤ B) (h : y * δ ^ n = δ ^ m)
    (w713276 : ∀ k : ℕ, 0 < k → k ≤ B → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (w713276 k hk (by omega)).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (w713276 (k + 1) k.succ_pos (by omega)).2

theorem w672166 (hG : w767388 G) (hA : v074912.w353828 G) (hRoot : w810085 G) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (K₀ : IntermediateField ℚ E.K) [IsAlgClosed K₀] (hτ : card E.τ ≤ g)
    (h0 : w854558 (G^[1] g) E.y 0) (h1 : w854558 (G^[1] g) E.y 1) {f : E.K} (hfK : f ∈ K₀)
    (w596599 : w854558 (G^[4] g) E.y f) {δ : O.ValueGroup}
    (hnone : ∀ z ∈ K₀, w854558 (G^[7] g) E.y z → O.valuation z ≠ δ) (k : ℕ) (hk : 0 < k) (w892758 : k ≤ G^[2] g) :
    δ ^ k ≠ O.valuation f ∧ δ ^ k ≠ (O.valuation f)⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨f, hfK⟩ : K₀) hk
  have hr' : (r : E.K) ^ k = f := by simpa using congrArg (fun t : K₀ => (t : E.K)) hr
  have w044520 : w854558 (G^[5] g) E.y (-f) := w745277 hA w596599
  have hrs : w854558 (G^[6] g) E.y (r : E.K) := by
    rw [Function.iterate_succ_apply']
    refine hRoot E (G^[5] g) (Polynomial.X ^ k - Polynomial.C f) r ?_ (Polynomial.X_pow_sub_C_ne_zero hk f) ?_ ?_ ?_
    · exact hτ.trans (hG.w016201 5 g)
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact w892758.trans (hG.w324033 (by norm_num) le_rfl)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with hjk hj0 hj0
      · omega
      · simpa using w037179 hG h1 (by norm_num : 1 ≤ 5)
      · simpa using w044520
      · simpa using w037179 hG h0 (by norm_num : 1 ≤ 5)
    · simp [hr']
  constructor
  · intro heq
    refine hnone r r.2 (w037179 hG hrs (by norm_num)) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, hr', heq]
  · intro heq
    refine hnone (r : E.K)⁻¹ (inv_mem r.2) (w507282 hA hrs) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, inv_pow, hr', map_inv₀, heq]

end w349211

open w349211

theorem w138010 : w900626 := by
  intro dual G G' hL w080602 w810432 hRoot factor E _ O g γ _ c hc w592256 strict D hD
  classical
  obtain ⟨hA, w890316, -⟩ := w080602
  have hG : w767388 G := hL.1
  let K₀ : IntermediateField ℚ E.K := w685470 (gen (c ∘ some))
  have : IsAlgClosed K₀ := w153390 _
  have hτ : card E.τ ≤ g := hc.1
  have hxs : w854558 g E.y (c none) := hc.2.2 none
  have h0 : w854558 (G^[1] g) E.y 0 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 0 (by simp)
  have h1 : w854558 (G^[1] g) E.y 1 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  have hxK : c none ∉ K₀ := fun h => w592256 (w544211.1 h)
  obtain ⟨w895075, w075527, w363752⟩ := w001747 dual K₀ fun h => hxK (w630803 K₀ h)
  have hxa : ∀ a ∈ K₀, c none - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  have hfin : {z | z ∈ K₀ ∧ w854558 (G^[1] g) E.y z}.Finite :=
    (w810432 E (G g) (hτ.trans (hG.w016201 1 g))).1.subset fun z hz => hz.2
  obtain ⟨a₀, ⟨w936193, w555764⟩, ha₀⟩ :=
    Set.exists_min_image _ (fun z => O.valuation (c none - z)) hfin ⟨0, zero_mem _, h0⟩
  have w527969 : O.valuation (c none - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hxa a₀ w936193)
  obtain ⟨b, w791419, hbs, w055743, w835231⟩ : ∃ b ∈ K₀, w854558 (G^[7] g) E.y b ∧ b ≠ 0 ∧
      (O.valuation b = O.valuation (c none - a₀) ∨
        (b = 1 ∧ ∀ z ∈ K₀, w854558 (G^[7] g) E.y z → O.valuation z ≠ O.valuation (c none - a₀))) := by
    by_cases hex : ∃ z ∈ K₀, w854558 (G^[7] g) E.y z ∧ O.valuation z = O.valuation (c none - a₀)
    · obtain ⟨z, w769612, hzs, w525928⟩ := hex
      refine ⟨z, w769612, hzs, fun h => w527969 ?_, Or.inl w525928⟩
      rw [← w525928, h, map_zero]
    · push Not at hex
      exact ⟨1, one_mem _, w037179 hG h1 (by norm_num), one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  obtain ⟨D', w477184, w228860⟩ : ∃ D' : Derivation ℚ E.K E.K, (∀ z ∈ K₀, D' z = D z) ∧
      D' (c none) = D a₀ + (c none - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (c none - a₀) * (D b / b) - D (c none)) • w895075, fun z hz => by simp [w075527 z hz],
      by simp [w363752]⟩
  rw [← w477184 a₀ w936193, ← w477184 b w791419] at w228860
  have w491870 : ∀ z ∈ K₀, w854558 (G^[9] g) E.y z → w352120 O strict D' z := by
    intro z hz hzs
    unfold w352120
    rw [w477184 z hz]
    exact hD z (w544211.1 hz) (w968506 (hL.le le_rfl (by norm_num)) hzs)
  refine ⟨D', fun z hz => w477184 z (w208048 _ hz), fun f hf w596599 => ?_⟩
  by_cases w029106 : f = 0
  · subst w029106
    simp [w352120]
  obtain ⟨a, R, n, hfac, w165695, w994966, haK, hRK⟩ := factor E g γ c f hc hf w029106 w596599
  have w812881 : a ∈ K₀ := w544211.2 haK
  have w895172 : ∀ β ∈ R, β ∈ K₀ := fun β hβ => w544211.2 (hRK β hβ).1
  have hn : ∀ β ∈ R, (n β).natAbs ≤ G g := fun β hβ => (hRK β hβ).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact w029106 (by rw [hfac, zero_mul])
  have w100740 : ∀ β ∈ R, w854558 (G^[3] g) E.y (a₀ - β) := fun β hβ => w736259 hG hA w555764 (w165695.2 β hβ)
  let P : Multiset E.K := R.val.bind fun β => Multiset.replicate (n β).toNat β
  let Q : Multiset E.K := R.val.bind fun β => Multiset.replicate (-n β).toNat β
  have hPR : ∀ β ∈ P + Q, β ∈ R := fun β hβ => (Multiset.mem_add.1 hβ).elim w990087 w990087
  have w728137 : ∀ h : E.K → E.K, a * (P.map h).prod / (Q.map h).prod =
      a * (∏ β ∈ R, h β ^ (n β).toNat) / ∏ β ∈ R, h β ^ (-n β).toNat := fun h => by
    rw [w572116, w572116]
  have w585466 : Multiset.card P ≤ G^[2] g :=
    (w220019 R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.v904578 (i := 1) w165695.1 le_rfl)
  have w216844 : Multiset.card Q ≤ G^[2] g :=
    (w220019 R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.v904578 (i := 1) w165695.1 le_rfl)
  have hf' : f = a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod := by
    rw [w728137, hfac, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun β _ => w719300 _ _
  have w752278 : ∀ β ∈ P + Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) := fun β hβ =>
    ha₀ β ⟨w895172 β (hPR β hβ), w165695.2 β (hPR β hβ)⟩
  have w683593 : ∀ β ∈ P, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => w752278 β (Multiset.mem_add.2 (Or.inl hβ))
  have w293824 : ∀ β ∈ Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => w752278 β (Multiset.mem_add.2 (Or.inr hβ))
  have w861848 : ∀ β ∈ R, w975961 O (c none) a₀ b β ∈ K₀ := by
    intro β hβ
    unfold w975961
    split_ifs
    · exact sub_mem w936193 (w895172 β hβ)
    · exact w791419
  have w572850 : a * (P.map (w975961 O (c none) a₀ b)).prod / (Q.map (w975961 O (c none) a₀ b)).prod ∈
      K₀ := by
    rw [w728137]
    exact div_mem (mul_mem w812881 (prod_mem fun β hβ => pow_mem (w861848 β hβ) _))
      (prod_mem fun β hβ => pow_mem (w861848 β hβ) _)
  have w965367 : w854558 (G^[8] g) E.y
      (a * (P.map (w975961 O (c none) a₀ b)).prod / (Q.map (w975961 O (c none) a₀ b)).prod) := by
    rw [w728137]
    refine w180339 hG w890316 (i := 7) (by norm_num) a _ R n (w037179 (i := 1) hG w994966 (by norm_num))
      (w037179 hG h1 (by norm_num)) (fun β hβ => ⟨?_, w759094 w055743 β⟩) w165695.1 hn
    unfold w975961
    split_ifs
    · exact w037179 hG (w100740 β hβ) (by norm_num)
    · exact hbs
  rw [hf']
  refine w237364 strict D' w055743 ha0 w228860 (fun β hβ => hxa β (w895172 β (hPR β hβ))) w752278
    (fun β hβ => w491870 _ (div_mem (sub_mem w936193 (w895172 β (hPR β hβ))) w791419)
      (w396815 hG hA (w037179 hG (w100740 β (hPR β hβ)) (by norm_num)) hbs)) ?_ ?_
    (w491870 _ w572850 (w037179 hG w965367 (by norm_num)))
  · intro β hβ heq
    rcases w835231 with hvb | ⟨rfl, hnone⟩
    · rw [map_div₀, heq, hvb, div_self w527969]
    · exact absurd heq (hnone _ (sub_mem w936193 (w895172 β (hPR β hβ)))
        (w037179 hG (w100740 β (hPR β hβ)) (by norm_num)))
  · rcases w835231 with hvb | ⟨rfl, hnone⟩
    · have w573381 : O.valuation (a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod) =
          O.valuation (a * (P.map (w975961 O (c none) a₀ b)).prod /
            (Q.map (w975961 O (c none) a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, w241996 hvb _ w683593, w241996 hvb _ w293824]
      exact fun h => w573381 ▸ h
    · intro hv1
      obtain ⟨m₁, hm₁, hn₁⟩ := w103101 P w683593
      obtain ⟨m₂, hm₂, hn₂⟩ := w103101 Q w293824
      have w447747 : O.valuation (Q.map (w975961 O (c none) a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨β, -, w918091⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact w759094 one_ne_zero β w918091
      have w122819 : w854558 (G^[4] g) E.y
          (a * (P.map (w975961 O (c none) a₀ 1)).prod / (Q.map (w975961 O (c none) a₀ 1)).prod) := by
        rw [w728137]
        refine w180339 hG w890316 (i := 3) le_rfl a _ R n (w037179 (i := 1) hG w994966 (by norm_num))
          (w037179 hG h1 (by norm_num)) (fun β hβ => ⟨?_, w759094 one_ne_zero β⟩) w165695.1 hn
        unfold w975961
        split_ifs
        · exact w100740 β hβ
        · exact w037179 hG h1 (by norm_num)
      refine w993018 (B := G^[2] g) w527969 (hm₁.trans w585466) (hm₂.trans w216844) ?_
        fun k hk w892758 => w672166 hG hA hRoot O K₀ hτ h0 h1 w572850 w122819 hnone k hk w892758
      rw [map_div₀, map_mul, hn₁, hn₂, div_eq_one_iff_eq (mul_ne_zero w447747 (pow_ne_zero _ w527969))] at hv1
      rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff w447747, mul_assoc, hv1, mul_comm]

end w439130.V.w214750.v518328
