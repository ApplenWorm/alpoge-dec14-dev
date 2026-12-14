import P.M85346
import P.M51105

noncomputable section

namespace w439130.w402975

open Polynomial IntermediateField V.w618655

section Doubling
variable {k Γ : Type} [Field k] [CharZero k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ)

theorem w741669 (h2 : v 2 < 1) (F : IntermediateField ℚ k) {a p q r c e : k} (ha : a ≠ 0) (w020604 : a ∈ F)
    (w567507 : p ∈ F) (w338216 : q ∈ F) (cF : c ∈ F) (w772004 : e ∈ F) (he : e ^ 2 = a * (c ^ 3 + p * c ^ 2 + q * c + r))
    (h1 : v 1 < v c) (hp : v p < v c) (hq : v q < v c) (hr : v r < v c) :
    ∃ c' ∈ F, ∃ e' ∈ F, e' ^ 2 = a * (c' ^ 3 + p * c' ^ 2 + q * c' + r) ∧ v c < v c' := by
  have c₀ : 0 < v c := zero_le.trans_lt h1
  have hc : c ≠ 0 := fun h => by simp [h] at c₀
  have small : ∀ x, v x < v c → v (x / c) < 1 := fun x hx => by rwa [map_div₀, div_lt_one₀ c₀]
  have int : ∀ x, v x < v c → x / c ∈ v.integer := fun x hx => (small x hx).le
  have w972648 : ∀ x ∈ v.integer, v (1 / c * x) < 1 := fun x hx => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' hx).trans_lt (small 1 h1)
  have hg : v (c ^ 3 + p * c ^ 2 + q * c + r) = v c ^ 3 := by
    have := v.map_one_add_of_lt (v.map_add_lt (small p hp)
      (w972648 _ (add_mem (int q hq) (mul_mem (int r hr) (int 1 h1)))))
    rw [← mul_one (v c ^ 3), ← this, ← map_pow, ← map_mul]
    congr 1
    field_simp
    ring
  have hN : v (c ^ 4 - 2 * q * c ^ 2 - 8 * r * c + q ^ 2 - 4 * p * r) = v c ^ 4 := by
    have := v.map_one_add_of_lt (w972648 _ (sub_mem (mul_mem (int 1 h1) (sub_mem (sub_mem (pow_mem (int q hq) 2)
      (mul_mem (ofNat_mem _ 4) (mul_mem (int p hp) (int r hr)))) (mul_mem (ofNat_mem _ 8) (int r hr))))
      (mul_mem (ofNat_mem _ 2) (int q hq))))
    rw [← mul_one (v c ^ 4), ← this, ← map_pow, ← map_mul]
    congr 1
    field_simp
    ring
  have g₀ : c ^ 3 + p * c ^ 2 + q * c + r ≠ 0 := fun h => by
    rw [h, map_zero] at hg
    exact (pow_pos c₀ 3).ne hg
  have e₀ : e ≠ 0 := fun h => mul_ne_zero ha g₀ (by rw [← he, h]; simp)
  obtain ⟨l, hl, lF⟩ : ∃ l, 2 * e * l = a * (3 * c ^ 2 + 2 * p * c + q) ∧ l ∈ F :=
    ⟨a * (3 * c ^ 2 + 2 * p * c + q) / (2 * e), by field_simp, div_mem (mul_mem w020604 (add_mem (add_mem
      (mul_mem (ofNat_mem _ 3) (pow_mem cF 2)) (mul_mem (mul_mem (ofNat_mem _ 2) w567507) cF)) w338216))
      (mul_mem (ofNat_mem _ 2) w772004)⟩
  obtain ⟨d, hd, w506766⟩ : ∃ d, l ^ 2 = a * (3 * c + p + d) ∧ d ∈ F :=
    ⟨l ^ 2 / a - 3 * c - p, by field_simp; ring,
      sub_mem (sub_mem (div_mem (pow_mem lF 2) w020604) (mul_mem (ofNat_mem _ 3) cF)) w567507⟩
  refine ⟨c + d, add_mem cF w506766, e + l * d, add_mem w772004 (mul_mem lF w506766),
    by linear_combination he + d * hl + d ^ 2 * hd, ?_⟩
  have key : 2 ^ 2 * (c ^ 3 + p * c ^ 2 + q * c + r) * (c + d) =
      c ^ 4 - 2 * q * c ^ 2 - 8 * r * c + q ^ 2 - 4 * p * r := by
    refine mul_left_cancel₀ (pow_ne_zero 2 ha) ?_
    linear_combination (2 * e * l + a * (3 * c ^ 2 + 2 * p * c + q)) * hl - 4 * l ^ 2 * he -
      4 * a * (c ^ 3 + p * c ^ 2 + q * c + r) * hd
  rw [← key, map_mul, map_mul, hg, map_pow] at hN
  by_contra h
  have : v 2 ^ 2 * v c ^ 3 * v (c + d) < 1 * v c ^ 3 * v c :=
    (mul_le_mul_right (not_lt.1 h) _).trans_lt (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le h2 two_ne_zero) (pow_pos c₀ 3)) c₀)
  rw [hN, one_mul, ← pow_succ] at this
  exact lt_irrefl _ this

end Doubling

variable {k : Type} [Field k] [CharZero k]

def w280684 (f : k[X]) : Prop := ∃ S : Set k, S.Finite ∧ ∀ F : IntermediateField ℚ k, S ⊆ F →
  {c | c ∈ F ∧ ∃ e ∈ F, e ^ 2 = aeval c f}.Infinite

theorem w564400 : w280684 (0 : k[X]) := ⟨∅, Set.finite_empty, fun F _ =>
  (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono (Set.range_subset_iff.2 fun n =>
    ⟨F.natCast_mem n, 0, zero_mem F, by simp⟩)⟩

theorem w923722 [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] {f : k[X]} (hf : f.natDegree = 3) : w280684 f := by
  let v := (Valued.v : Valuation (PadicAlgCl 2) NNReal).comap (IsAlgClosed.lift : k →ₐ[ℚ] PadicAlgCl 2).toRingHom
  have h2 : v 2 < 1 := by
    have := PadicAlgCl.valuation_p 2
    rw [Nat.cast_ofNat] at this
    rw [Valuation.comap_apply, map_ofNat, this]
    norm_num
  have ha : f.coeff 3 ≠ 0 := by
    rw [← hf, coeff_natDegree, leadingCoeff_ne_zero]
    rintro rfl
    simp at hf
  obtain ⟨a, p, q, r, ha, val⟩ : ∃ a p q r : k, a ≠ 0 ∧ ∀ c, aeval c f = a * (c ^ 3 + p * c ^ 2 + q * c + r) :=
    ⟨_, f.coeff 2 / f.coeff 3, f.coeff 1 / f.coeff 3, f.coeff 0 / f.coeff 3, ha, fun c => by
      rw [aeval_eq_sum_range, hf]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_mul]
      field_simp
      ring⟩
  obtain ⟨b, -, hb⟩ := Set.exists_max_image {1, p, q, r} v (Set.toFinite _) ⟨1, by simp⟩
  have b₀ : 0 < v b := one_pos.trans_le (by simpa using hb 1 (by simp))
  have w641148 : v b < v (b / 2) := by
    rw [map_div₀, lt_div_iff₀ (pos_iff_ne_zero.2 (by simp))]
    exact mul_lt_of_lt_one_right b₀ h2
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (aeval (b / 2) f) two_pos
  refine ⟨{a, p, q, b / 2, e}, Set.toFinite _, fun F hF fin => ?_⟩
  obtain ⟨c, ⟨cF, e', w772004, w681963⟩, hc⟩ := Set.exists_max_image _ v fin ⟨b / 2, hF (by simp), e, hF (by simp), he⟩
  have lt : ∀ x ∈ ({1, p, q, r} : Set k), v x < v c := fun x hx =>
    ((hb x hx).trans_lt w641148).trans_le (hc _ ⟨hF (by simp), e, hF (by simp), he⟩)
  obtain ⟨c', w823501, e'', w717696, h, w972648⟩ := w741669 v h2 F ha (hF (by simp)) (hF (by simp)) (hF (by simp)) cF w772004
    (w681963.trans (val c)) (lt 1 (by simp)) (lt p (by simp)) (lt q (by simp)) (lt r (by simp))
  exact w972648.not_ge (hc c' ⟨w823501, e'', w717696, h.trans (val c').symm⟩)

omit [CharZero k] in
theorem w319761 (f : k[X]) (P : MvPolynomial (Fin 2) k) : ∃ a b : k[X], ∀ (A : Type) [CommRing A] [Algebra k A]
    (t w : A), w ^ 2 = aeval t f → MvPolynomial.aeval ![t, w] P = aeval t a + aeval t b * w := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, fun A _ _ t w _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨a, b, h⟩ := hP
    obtain ⟨a', b', h'⟩ := hQ
    exact ⟨a + a', b + b', fun A _ _ t w e => by rw [map_add, h A t w e, h' A t w e, map_add, map_add]; ring⟩
  | mul_X P i hP =>
    obtain ⟨a, b, h⟩ := hP
    fin_cases i
    · exact ⟨a * X, b * X, fun A _ _ t w e => by rw [map_mul, h A t w e]; simp; ring⟩
    · exact ⟨b * f, a, fun A _ _ t w e => by rw [map_mul, h A t w e, map_mul, ← e]; simp; ring⟩

theorem w374898 {R ι : Type} [CommRing R] (r : ι → R) (s : R) (H : MvPolynomial ι ℤ) : ∃ (P : R) (N : ℕ),
    ∀ (A : Type) [Field A] (θ : R →+* A), θ s ≠ 0 → MvPolynomial.aeval (fun i => θ (r i) / θ s) H * θ s ^ N = θ P := by
  induction H using MvPolynomial.induction_on with
  | C c => exact ⟨c, 0, fun A _ θ _ => by simp⟩
  | add H H' h h' =>
    obtain ⟨P, N, h⟩ := h
    obtain ⟨P', N', h'⟩ := h'
    exact ⟨P * s ^ N' + P' * s ^ N, N + N', fun A _ θ e => by
      rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← h A θ e, ← h' A θ e]
      ring⟩
  | mul_X H i h =>
    obtain ⟨P, N, h⟩ := h
    exact ⟨P * r i, N + 1, fun A _ θ e => by
      rw [map_mul, map_mul, ← h A θ e, MvPolynomial.aeval_X]
      field_simp
      ring⟩

variable {E ι : Type} [Field E] [Algebra k E] [Fintype ι]

theorem w347060 [Algebra.IsAlgebraic ℚ k] {f : k[X]} {t w : E} (hf : w280684 f) (top : k⟮t, w⟯ = ⊤)
    (hw : w ^ 2 = aeval t f) (ind : ∀ a b : k[X], aeval t a + aeval t b * w = 0 → a = 0 ∧ (b = 0 ∨ f = 0))
    (x : ι → E) (i₀ : ι) (hx : ∀ c, x i₀ ≠ algebraMap k E c) (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧
      {z : ι → F | w440010 x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Infinite := by
  classical
  let ψ := (MvPolynomial.aeval ![t, w] : MvPolynomial (Fin 2) k →ₐ[k] E).toRingHom
  have quot : ∀ i, ∃ r s, ψ s ≠ 0 ∧ x i = ψ r / ψ s := fun i => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_range_iff k ![t, w] (x i)).1 (by
      rw [show Set.range ![t, w] = {t, w} by simp [Set.pair_comm], top]
      trivial)
    by_cases hs : ψ s = 0
    · exact ⟨0, 1, by simp, h.trans (by rw [show MvPolynomial.aeval ![t, w] s = 0 from hs]; simp)⟩
    · exact ⟨r, s, hs, h⟩
  obtain ⟨r, s, hs, hr⟩ : ∃ (r : ι → _) (s : _), ψ s ≠ 0 ∧ x = fun i => ψ (r i) / ψ s := by
    choose r s hs h using quot
    have ne : ∀ A : Finset ι, ψ (∏ j ∈ A, s j) ≠ 0 := fun A => by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j _ => hs j
    refine ⟨fun i => r i * ∏ j ∈ Finset.univ.erase i, s j, _, ne Finset.univ, funext fun i => ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_mul, mul_div_mul_right _ _ (ne _), h]
  obtain ⟨S, hS, w817902⟩ := hf
  have fin : (S ∪ (s.coeffs ∪ ⋃ i, (r i).coeffs) : Set k).Finite :=
    hS.union ((Finset.finite_toSet _).union (Set.finite_iUnion fun _ => Finset.finite_toSet _))
  have := fin.to_subtype
  refine ⟨_, finiteDimensional_adjoin (S := S ∪ (s.coeffs ∪ ⋃ i, (r i).coeffs)) fun c _ =>
    (Algebra.IsAlgebraic.isAlgebraic c).isIntegral, ?_⟩
  have sub := subset_adjoin ℚ (S ∪ (s.coeffs ∪ ⋃ i, (r i).coeffs) : Set k)
  generalize adjoin ℚ (S ∪ (s.coeffs ∪ ⋃ i, (r i).coeffs) : Set k) = F at sub
  have inf := (w817902 F (Set.subset_union_left.trans sub)).to_subtype
  set A := {c | c ∈ F ∧ ∃ e ∈ F, e ^ 2 = aeval c f}
  choose e w772004 he using fun c : A => c.2.2
  let φ := fun c : A => (MvPolynomial.aeval ![c.1, e c] : MvPolynomial (Fin 2) k →ₐ[k] k).toRingHom
  have zero : ∀ P c, ψ P = 0 → φ c P = 0 := fun P c h => by
    obtain ⟨a, b, hP⟩ := w319761 f P
    obtain ⟨rfl, hb⟩ := ind a b ((hP E t w hw).symm.trans h)
    refine (hP k _ _ (he c)).trans ?_
    rcases hb with rfl | h₀
    · simp
    · simp [pow_eq_zero_iff two_ne_zero |>.1 ((he c).trans (by rw [h₀, map_zero]))]
  have w312980 : ∀ P, ψ P ≠ 0 → {c | φ c P = 0}.Finite := fun P h => by
    obtain ⟨a, b, hP⟩ := w319761 f P
    replace h : aeval t a + aeval t b * w ≠ 0 := hP E t w hw ▸ h
    have ne : a ^ 2 - b ^ 2 * f ≠ 0 := fun h₀ => by
      have := congrArg (aeval t) h₀
      simp only [map_sub, map_mul, map_pow, map_zero, ← hw] at this
      obtain ⟨rfl, hb⟩ := ind a (-b) (mul_left_cancel₀ h (by rw [map_neg]; linear_combination this))
      rcases hb with hb | h₀
      · simp [neg_eq_zero.1 hb] at h
      · simp [pow_eq_zero_iff two_ne_zero |>.1 (hw.trans (by rw [h₀, map_zero]))] at h
    refine ((finite_setOfPred_isRoot ne).preimage Subtype.val_injective.injOn).subset fun c hc => ?_
    have := (hP k _ _ (he c)).symm.trans hc
    show aeval c.1 (a ^ 2 - b ^ 2 * f) = 0
    simp only [map_sub, map_mul, map_pow, ← he c]
    linear_combination (aeval c.1 a - aeval c.1 b * e c) * this
  have mem : ∀ c (P : MvPolynomial (Fin 2) k), (P.coeffs : Set k) ⊆ F → φ c P ∈ F := fun c P h =>
    MvPolynomial.eval₂_mem (fun i hi => h (MvPolynomial.coeff_mem_coeffs i (MvPolynomial.mem_support_iff.1 hi)))
      fun i => by fin_cases i; exacts [c.2.1, w772004 c]
  let z : A → ι → F := fun c i => ⟨φ c (r i) / φ c s, div_mem
    (mem c _ fun a h => sub (.inr (.inr (Set.mem_iUnion.2 ⟨i, h⟩)))) (mem c _ fun a h => sub (.inr (.inl h)))⟩
  have val : ∀ c (H : MvPolynomial ι ℤ), MvPolynomial.aeval (z c) H = 0 ↔
      MvPolynomial.aeval (fun i => φ c (r i) / φ c s) H = 0 := fun c H =>
    (MvPolynomial.aeval_algebraMap_eq_zero_iff_of_injective (B := k) (algebraMap F k).injective).symm
  obtain ⟨P, N, hP⟩ := w374898 r s ρ
  have P₀ : ψ P ≠ 0 := hP E ψ hs ▸ mul_ne_zero (hr ▸ hρ) (pow_ne_zero _ hs)
  intro hfin
  refine (Set.infinite_univ.sdiff ((w312980 s hs).union (w312980 P P₀))) (Set.Finite.of_finite_fibers z (hfin.subset ?_) ?_)
  · rintro _ ⟨c, ⟨-, hc⟩, rfl⟩
    have s₀ : φ c s ≠ 0 := fun h => hc (.inl h)
    refine ⟨fun H hH => (val c H).2 ?_, fun h => hc (.inr ?_)⟩
    · obtain ⟨Q, n, hQ⟩ := w374898 r s H
      have := zero Q c (by rw [← hQ E ψ hs, ← hr, hH, zero_mul])
      rw [← hQ k _ s₀] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ s₀)
    · show φ c P = 0
      rw [← hP k _ s₀, (val c ρ).1 h, zero_mul]
  · rintro y -
    refine (w312980 (r i₀ - MvPolynomial.C (y i₀ : k) * s) fun h => hx (y i₀) ?_).subset fun c ⟨⟨_, hc⟩, hy⟩ => ?_
    · rw [map_sub, map_mul, sub_eq_zero] at h
      rw [hr]
      simp only [h, mul_div_cancel_right₀ _ hs]
      exact MvPolynomial.algHom_C _ _
    · have s₀ : φ c s ≠ 0 := fun h => hc (.inl h)
      show φ c _ = 0
      rw [map_sub, map_mul, show φ c (MvPolynomial.C _) = _ from MvPolynomial.algHom_C _ _, ← show z c = y from hy]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ s₀).symm

theorem v896483 [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] (h : w057554.w583915 k E) (x : ι → E) (i₀ : ι)
    (hx : Transcendental k (x i₀)) (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧
      {z : ι → F | w440010 x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Infinite := by
  have ne : ∀ c, x i₀ ≠ algebraMap k E c := fun c e => hx (e ▸ isAlgebraic_algebraMap c)
  rcases h with ⟨t, ht⟩ | ⟨f, t, w, -, hf, ht, top, hw, two⟩
  · have tr : Transcendental k t := fun alg => hx (mem_algebraicClosure_iff.1
      ((adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 alg)) (ht.ge mem_top)))
    exact w347060 (t := t) (w := 0) w564400 (top_unique (ht.ge.trans (adjoin.mono _ _ _ (by simp)))) (by simp)
      (fun a b e => ⟨transcendental_iff.1 tr a (by simpa using e), .inr rfl⟩) x i₀ ne ρ hρ
  · refine w347060 (w923722 hf) top hw (fun a b e => ?_) x i₀ ne ρ hρ
    have hb : b = 0 := by
      by_contra hb
      have b₀ : aeval t b ≠ 0 := fun h => hb (transcendental_iff.1 ht b h)
      have : k⟮t⟯ = ⊤ := top_unique (top.ge.trans (adjoin_le_iff.2 (Set.pair_subset (mem_adjoin_simple_self k t)
        ((mem_adjoin_simple_iff k w).2 ⟨-a, b, by rw [eq_div_iff b₀, map_neg]; linear_combination e⟩))))
      rw [finrank_eq_one_iff_eq_top.2 this] at two
      omega
    exact ⟨transcendental_iff.1 ht a (by simpa [hb] using e), .inl hb⟩

end w439130.w402975
