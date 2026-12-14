import P.M33989
import P.M19154
set_option autoImplicit false
noncomputable section
namespace w258468.w329800.W
open IntermediateField Set w258468.W Polynomial
open w803620 (w746031 ht v021549 w017923 w647261 w161048 w549013)
open w955610 (Over)
open scoped Classical
section
variable (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def w732326 (z : ι → K) (m : ℕ) (w : K) : Prop := ∀ O, Over k O → O.valuation w ≤ ht z O ^ m
variable {k} {z : ι → K} {m m' : ℕ} {w w' φ : K}
theorem w732326.mono (h : w732326 k z m w) (l : m ≤ m') : w732326 k z m' w := fun O o => (h O o).trans (pow_le_pow_right₀ (w017923 _ _) l)
theorem w732326.v121055 (h : w732326 k z m (φ * w)) (h' : w732326 k z m (φ * w')) : w732326 k z m (φ * (w - w')) := fun O o => by
  rw [mul_sub]
  exact O.valuation.map_sub_le (h O o) (h' O o)
theorem w732326.mul (h : w732326 k z m w) (h' : w732326 k z m' w') : w732326 k z (m + m') (w * w') := fun O o => by
  rw [map_mul, pow_add]
  exact mul_le_mul' (h O o) (h' O o)
theorem w732326.pow (h : w732326 k z m w) (e : ℕ) : w732326 k z (m * e) (w ^ e) := fun O o => by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left' (h O o) e
theorem w437390 (i : ι) : w732326 k z 1 (z i) := fun O _ => (w647261 z O i).trans_eq (pow_one _).symm
theorem w627923 (q : MvPolynomial ι k) : w732326 k z q.totalDegree (MvPolynomial.aeval z q) := fun O o => by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine O.valuation.map_sum_le fun α hα => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans ((Finset.prod_le_prod (g := fun i => ht z O ^ α i) fun i _ => ?_).trans ?_)
  · rw [map_pow]
    exact pow_le_pow_left' (w647261 z O i) _
  · rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (w017923 _ _) (MvPolynomial.le_totalDegree hα)
variable {F κ : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype κ]
theorem w905908 {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c
theorem w732326.up {y : κ → F} {a : F} (s : ∀ i, algebraMap F K (y i) ∈ range z) (h : w732326 k y m a) : w732326 k z m (algebraMap F K a) := fun O o => by
  obtain ⟨β, hβ, -, e⟩ := w549013 (b := y) (O := O.comap (algebraMap F K))
  have := h _ (w905908 o)
  rw [← e, ← map_pow, ValuationSubring.valuation_le_iff] at this
  obtain ⟨c, rfl⟩ := this
  rw [map_mul, map_mul, map_pow, map_pow]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)).trans (pow_le_pow_left' ?_ _)
  rcases hβ with rfl | ⟨i, rfl⟩
  · rw [map_one, map_one]
    exact w017923 _ _
  · obtain ⟨j, e⟩ := s i
    exact e ▸ w647261 z O j

theorem w384715 {O : ValuationSubring K} {g : K[X]} : g ∈ liftsRing (algebraMap O K) ↔ ∀ i, g.coeff i ∈ O := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  exact forall_congr' fun i => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
theorem w856660 {O : ValuationSubring K} {a : K} (h : a ∈ O) : C a ∈ liftsRing (algebraMap O K) := ⟨C ⟨a, h⟩, map_C _⟩
theorem w047497 {O : ValuationSubring K} (g : O[X]) (x : O) : O.valuation ((g.map (algebraMap O K)).eval (x : K)) ≤ 1 := by
  have : (g.map (algebraMap O K)).eval (x : K) = algebraMap O K (g.eval x) := (eval_map_algebraMap g _).trans (aeval_algebraMap_apply_eq_algebraMap_eval x g)
  rw [this]
  exact O.valuation_le_one _
theorem w414807 {O : ValuationSubring K} {g : K[X]} {x : K} (h : g ∈ liftsRing (algebraMap O K)) (w097175 : g.Monic) (e : g.eval x = 0) : x ∈ O := by
  obtain ⟨g₀, rfl, -, m₀⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_liftsRing _ _).2 h) w097175
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (x := x) ⟨g₀, m₀, by rwa [eval₂_eq_eval_map]⟩
  exact y.2
theorem w115725 {O : ValuationSubring K} {g G : K[X]} {x : K} (hx : x ∈ O) (h : g ∈ liftsRing (algebraMap O K)) (H : G ∈ liftsRing (algebraMap O K))
    (l : O.valuation g.leadingCoeff = 1) (d : g ∣ G) (u : O.valuation (G.eval x) = 1) : O.valuation (g.eval x) = 1 := by
  have w702372 : g.leadingCoeff ≠ 0 := fun e => by simp [e] at l
  have li : O.valuation g.leadingCoeff⁻¹ = 1 := by rw [map_inv₀, l, inv_one]
  obtain ⟨g₀, e₀, -, m₀⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_liftsRing _ _).2 (mul_mem h (w856660 ((O.valuation_le_one_iff _).1 li.le))))
    (monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.1 w702372))
  obtain ⟨G₀, rfl⟩ := H
  obtain ⟨q, rfl⟩ := (map_dvd_map (algebraMap O K) Subtype.val_injective (y := G₀) m₀).1 (by
    rw [e₀]
    exact ((isUnit_C.2 (inv_ne_zero w702372).isUnit).mul_right_dvd).2 d)
  have a := w047497 g₀ ⟨x, hx⟩
  rw [coe_mapRingHom, Polynomial.map_mul, eval_mul, map_mul] at u
  have b := le_antisymm a (u.ge.trans (mul_le_of_le_one_right' (w047497 q ⟨x, hx⟩)))
  rwa [e₀, eval_mul, eval_C, map_mul, li, mul_one] at b
end

theorem v952775 (x : ℕ) (h : 2 ≤ x) : x ≤ x ^ 4 ∧ (x ^ 4 + 1) ^ (3 * x ^ 4 + 2) ≤ x ^ x ^ 9 := by
  have a : x ≤ x ^ 4 := Nat.le_self_pow (by omega) x
  have b : x ^ 4 + 1 ≤ x ^ 5 := by rw [pow_succ x 4]; nlinarith
  have c : 2 ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left h 5
  refine ⟨a, (Nat.pow_le_pow_left b _).trans ((pow_mul x _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) ?_))⟩
  rw [show x ^ 9 = x ^ 5 * x ^ 4 from pow_add x 5 4]
  nlinarith

theorem w204939 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {z : ι → K} {m : ℕ} {w : K} : w806956 k z m ![w] ↔ ∃ φ ≠ 0, w732326 k z m φ ∧ w732326 k z m (φ * w) := by
  refine exists_congr fun φ => and_congr_right fun _ => ⟨fun h => ⟨fun O o => (le_mul_of_one_le_right' (w017923 _ _)).trans (h O o), fun O o => ?_⟩, fun ⟨a, b⟩ O o => ?_⟩
  · rw [map_mul]
    exact (mul_le_mul' le_rfl (w647261 ![w] O 0)).trans (h O o)
  · obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := w549013 (b := ![w]) (O := O)
    · rw [← e, map_one, mul_one]
      exact a O o
    · rw [← e, ← map_mul, Subsingleton.elim i 0]
      exact b O o

theorem v537254 (w939172 : w258468.W.w358022) (w130539 : w258468.W.w928547) (w511153 : w258468.W.w696546) (w612241 : w258468.W.w416029) (eta : w803620.w584885) {k F K : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] {n d S B : ℕ} (al : w123946 n S B) (d2 : 2 ≤ d) (nd : n ≤ d) (hS : (d + 1) ^ (3 * d + 2) ≤ S) {z : Fin (n + 1) → K} {y : Fin n → F}
    (e : ∀ i, algebraMap F K (y i) = z i.succ) (tb : IsTranscendenceBasis k z) (fg : v021549 k K) (top : adjoin k (range y) = ⊤) (tr : Transcendental F (z 0)) {T : Set K}
    {p : MvPolynomial (Fin (n + 1)) k} (p0 : p ≠ 0) (pd : p.totalDegree ≤ d) (hp : ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 →
      w265173 (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1) :
    ∃ Ξ : Finset K, Ξ.card ≤ (B + S) ^ 2 ∧ (∀ ξ ∈ Ξ, w806956 k z ((B + S) ^ 2) ![ξ]) ∧ w775528 k (Fin (n + 1)) T Ξ := by
  have := w803620.w684624 k K
  have := w803620.w684624 k F
  obtain ⟨P, w188036, w544874, w719490⟩ : ∃ P : F[X], aeval (z 0) P = MvPolynomial.aeval z p ∧ P.natDegree ≤ d ∧ ∀ i, w732326 k y d (P.coeff i) := by
    let Φ : MvPolynomial (Fin (n + 1)) k →ₐ[k] F[X] := (mapAlgHom (MvPolynomial.aeval y)).comp (MvPolynomial.finSuccEquiv k n).toAlgHom
    have h : ((aeval (z 0) : F[X] →ₐ[F] K).restrictScalars k).comp Φ = MvPolynomial.aeval z := MvPolynomial.algHom_ext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [Φ, MvPolynomial.finSuccEquiv_X_zero]
      · simp [Φ, MvPolynomial.finSuccEquiv_X_succ, e]
    refine ⟨Φ p, DFunLike.congr_fun h p, natDegree_map_le.trans (((MvPolynomial.natDegree_finSuccEquiv p).trans_le (MvPolynomial.degreeOf_le_totalDegree p 0)).trans pd), fun i => ?_⟩
    have : (Φ p).coeff i = MvPolynomial.aeval y ((MvPolynomial.finSuccEquiv k n p).coeff i) := coeff_map _ i
    rw [this]
    refine (w627923 _).mono ?_
    rcases eq_or_ne ((MvPolynomial.finSuccEquiv k n p).coeff i) 0 with h | h
    · rw [h]; exact Nat.zero_le _
    · exact ((Nat.le_add_right _ i).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p i h)).trans pd
  have P0 : P ≠ 0 := fun h => p0 (tb.1.eq_zero_of_aeval_eq_zero p (by rw [← w188036, h, map_zero]))
  obtain ⟨c, w382967⟩ : ∃ c, P.leadingCoeff = c := ⟨_, rfl⟩
  have c0 : c ≠ 0 := w382967 ▸ leadingCoeff_ne_zero.2 P0
  have w246440 : w732326 k y d c := w382967 ▸ w719490 _
  obtain ⟨f, A, N, w357546, w085608, fd, ne, w929975, w269440, hb⟩ := w612241 k F d (P * C c⁻¹) (w382967 ▸ monic_mul_leadingCoeff_inv P0) ((natDegree_mul_C_le _ _).trans w544874)
  obtain ⟨u, w012213⟩ : ∃ u, (d + 1) ^ (3 * d) = u := ⟨_, rfl⟩
  have u1 : d.factorial ≤ u := (Nat.factorial_le_pow d).trans ((Nat.pow_le_pow_left (Nat.le_succ d) d).trans (w012213 ▸ Nat.pow_le_pow_right (by omega) (by omega)))
  have w780697 : d ≤ u := (Nat.self_le_factorial d).trans u1
  have w991243 : (d + 1) ^ 6 ≤ S := (Nat.pow_le_pow_right (by omega) (by omega)).trans hS
  have u4 : 2 * (d * u + u) ≤ S := by
    rw [pow_add, w012213] at hS
    nlinarith [Nat.zero_le (d * d * u), Nat.mul_le_mul_right u (Nat.mul_le_mul d2 d2)]
  have w801816 : (d + 1) + (d + 1) * (d + 1) + 1 ≤ (d + 1) ^ 3 := by nlinarith [Nat.mul_le_mul d2 d2, Nat.zero_le (d * d * d)]
  have w287050 : (d + 1) ^ 3 ≤ S := (Nat.pow_le_pow_right (by omega) (by omega)).trans w991243
  rw [w012213] at hb
  have w425015 : c ^ u ≠ 0 := pow_ne_zero _ c0
  have w277002 := w246440.pow u
  have w747348 : ∀ a ∈ ↑A ∪ range f.coeff, w732326 k y (d * u) (c ^ u * a) := fun a ha O o => by
    have v0 : 0 < O.valuation c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 c0)
    have := hb O o (ht y O ^ d / O.valuation c) ((one_le_div₀ v0).2 (w246440 O o)) (fun i => by
      rw [coeff_mul_C, map_mul, map_inv₀, div_eq_mul_inv]
      exact mul_le_mul' (w719490 i O o) le_rfl) a ha
    rwa [div_pow, le_div_iff₀ (pow_pos v0 _), ← pow_mul, ← map_pow, ← map_mul, mul_comm a] at this
  have ind : AlgebraicIndependent k y := .of_comp (IsScalarTower.toAlgHom k F K) (by
    convert tb.1.comp _ (Fin.succ_injective n) using 1
    exact funext e)
  have w506766 : ∀ {w : F}, w732326 k y (d * u + u) (c ^ u * w) → w806956 k y S ![w] := fun h => w204939.2 ⟨_, w425015, w277002.mono (by omega), h.mono (by omega)⟩
  obtain ⟨Ξ, w646064, w517936, w321856⟩ := al k F y 1 (insert c (Finset.univ.image y ∪ A.offDiag.image fun q => q.1 - q.2)) ⟨by omega,
    ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, top.ge mem_top⟩ : adjoin k (range y)))⟩,
    eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (subset_insert _ _))), by rw [top, IntermediateField.finrank_top]; omega, by
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans ?_)
        (Finset.card_image_le.trans ?_))) 1) (w801816.trans w287050))
      · rw [Finset.card_univ, Fintype.card_fin]; omega
      · rw [Finset.offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul w929975 w929975), by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag]
      rintro (h | ⟨i, -, h⟩ | ⟨q, h, h'⟩)
      · exact c0 h.symm
      · exact ind.ne_zero i h
      · exact h.2.2 (sub_eq_zero.1 h'), fun τ hτ => w506766 (by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag] at hτ
      rcases hτ with rfl | rfl | ⟨i, -, rfl⟩ | ⟨q, h, rfl⟩
      · rw [mul_one]; exact w277002.mono (by omega)
      · exact (w277002.mul w246440).mono (by omega)
      · exact (w277002.mul (w437390 i)).mono (by omega)
      · exact ((w747348 _ (.inl h.1)).v121055 (w747348 _ (.inl h.2.1))).mono (by omega))⟩
  obtain ⟨t, w368920⟩ : ∃ t, aeval (z 0) f = t := ⟨_, rfl⟩
  have tt : Transcendental F t := w368920 ▸ tr.aeval f w085608.ne' (by rw [w357546.leadingCoeff]; exact one_mem _)
  have := w803620.w684624 F F⟮t⟯
  have : IsScalarTower k F⟮t⟯ K := .of_algebraMap_eq fun _ => rfl
  have c1 := w130539 k F F⟮t⟯ n (AdjoinSimple.gen F t) A _ _ ((transcendental_algebraMap_iff (algebraMap F⟮t⟯ K).injective).1 tt)
    (lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)) ne
    (fun a ha a' ha' h => by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag]
      exact .inr (.inr ⟨(a, a'), ⟨ha, ha', h⟩, rfl⟩)) w321856
  have w114788 : (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)).Monic := (w357546.map _).sub_of_left (degree_C_le.trans_lt (by
    rw [w357546.degree_map]
    exact natDegree_pos_iff_degree_pos.1 w085608))
  have w013014 : aeval (z 0) (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)) = 0 := by
    rw [map_sub, aeval_map_algebraMap, aeval_C, w368920, AdjoinSimple.algebraMap_gen, sub_self]
  have w872670 : (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)).map (algebraMap F⟮t⟯ K) = f.map (algebraMap F K) - C t := by
    rw [Polynomial.map_sub, Polynomial.map_map, map_C, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_eq]
  have w582664 : ∀ M : IntermediateField F⟮t⟯ K, z 0 ∈ M → adjoin k (range z) ≤ (M.restrictScalars F).restrictScalars k := fun M h => adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    refine Fin.cases h (fun i => ?_) i
    rw [← e]
    exact (M.restrictScalars F).algebraMap_mem _)
  have : Algebra.IsAlgebraic F⟮t⟯ K := ⟨fun a => by
    have h1 := (tb.isAlgebraic_field.isAlgebraic a).tower_top_of_subalgebra_le (A := (adjoin k (range z)).toSubalgebra)
      (B := (((algebraicClosure F⟮t⟯ K).restrictScalars F).restrictScalars k).toSubalgebra) (w582664 _ (mem_algebraicClosure_iff'.2 ⟨_, w114788, w013014⟩))
    have h2 : IsAlgebraic (algebraicClosure F⟮t⟯ K) a := h1
    exact h2.restrictScalars _⟩
  have c2 := w511153 k F⟮t⟯ K (w803620.v021549.fin (w803620.v021549.top (k := k) (Ω := F⟮t⟯) (K := K) fg)) _ _ _ T c1 fun O o hu => by
    have h1 : ∀ τ ∈ insert c (Finset.univ.image y ∪ A.offDiag.image fun q => q.1 - q.2), O.valuation (algebraMap F K τ) = 1 := fun τ h => hu _ (.inl ⟨τ, h, rfl⟩)
    have h2 : ∀ a ∈ A, O.valuation (t - algebraMap F K a) = 1 := fun a h => hu _ (.inr ⟨a, h, rfl⟩)
    have h3 : ∀ i, algebraMap F K (y i) ∈ O := fun i => (O.valuation_le_one_iff _).1 (h1 _ (by simp)).le
    have h4 := h1 c (Finset.mem_insert_self _ _)
    have h5 : ∀ {m a}, w732326 k y m a → O.valuation (algebraMap F K a) ≤ 1 := fun h =>
      (h.up (z := algebraMap F K ∘ y) (fun i => ⟨i, rfl⟩) O o).trans (pow_le_one' (w161048 le_rfl fun i => (O.valuation_le_one_iff _).2 (h3 i)) _)
    have w911673 : ∀ a ∈ ↑A ∪ range f.coeff, algebraMap F K a ∈ O := fun a ha => by
      have := h5 (w747348 a ha)
      rwa [map_mul, map_mul, map_pow, map_pow, h4, one_pow, one_mul, O.valuation_le_one_iff] at this
    have h7 : t ∈ O := by
      obtain ⟨a, ha⟩ := ne
      simpa using O.add_mem _ _ ((O.valuation_le_one_iff _).1 (h2 a ha).le) (w911673 a (.inl ha))
    have l1 : f.map (algebraMap F K) ∈ liftsRing (algebraMap O K) := w384715.2 fun i => by rw [coeff_map]; exact w911673 _ (.inr ⟨i, rfl⟩)
    have w079641 := sub_mem l1 (w856660 h7)
    rw [← w872670] at w079641
    have z0 : z 0 ∈ O := w414807 w079641 (w114788.map _) (by rwa [eval_map_algebraMap])
    have w659517 : ((∏ a ∈ A, (f - C a)) ^ N).map (algebraMap F K) = (∏ a ∈ A, (f.map (algebraMap F K) - C (algebraMap F K a))) ^ N := by
      simp only [Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sub, map_C]
    have w570789 := pow_mem (prod_mem fun a (ha : a ∈ A) => sub_mem l1 (w856660 (w911673 a (.inl ha)))) N
    rw [← w659517] at w570789
    have un : ∀ g : F[X], (∀ i, algebraMap F K (g.coeff i) ∈ O) → O.valuation (algebraMap F K g.leadingCoeff) = 1 → g ∣ P * C c⁻¹ * derivative f →
        O.valuation (aeval (z 0) g) = 1 := fun g a b h => by
      rw [← eval_map_algebraMap]
      refine w115725 z0 (w384715.2 fun i => by rw [coeff_map]; exact a i) w570789
        (by rwa [leadingCoeff_map]) (Polynomial.map_dvd _ (h.trans w269440)) ?_
      rw [w659517, eval_pow, eval_prod, map_pow, map_prod, Finset.prod_eq_one, one_pow]
      intro a ha
      rw [eval_sub, eval_C, eval_map_algebraMap, w368920, h2 a ha]
    obtain ⟨r1, r2⟩ := hp O o (fun i => Fin.cases z0 (fun i => e i ▸ h3 i) i)
      (w188036 ▸ un P (fun i => (O.valuation_le_one_iff _).1 (h5 (w719490 i))) (w382967 ▸ h4) ((dvd_mul_right _ _).mul_right _))
    refine ⟨fun δ hδ => r1 δ fun a ha => eta F⟮t⟯ K O (z 0) _ δ ⟨w114788, w013014, fun i => by rw [← coeff_map]; exact w384715.1 w079641 i, ?_⟩ hδ a
      (w582664 F⟮t⟯⟮z 0⟯ (mem_adjoin_simple_self _ _) ha :), r2⟩
    rw [derivative_sub, derivative_C, sub_zero, derivative_map, aeval_map_algebraMap]
    refine un _ (fun i => ?_) ?_ (dvd_mul_left _ _)
    · rw [coeff_derivative, map_mul]
      refine O.mul_mem _ _ (w911673 _ (.inr ⟨_, rfl⟩)) ?_
      rw [map_add, map_natCast, map_one]
      exact O.add_mem _ _ (natCast_mem O i) O.one_mem
    · rw [leadingCoeff_derivative, w357546.leadingCoeff, one_mul, map_natCast]
      have a := (O.valuation_le_one_iff _).2 (o (f.natDegree : k)⁻¹)
      rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 w085608.ne')))] at a
      exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) a
  obtain ⟨G, hG⟩ : ∃ G : Finset K, G = insert 1 (A.image (fun a => t - algebraMap F K a) ∪ Finset.image₂ (fun a a' => algebraMap F K (a - a')) A A) := ⟨_, rfl⟩
  have cG : G.card ≤ (d + 1) ^ 3 := ((congrArg Finset.card hG).trans_le (Finset.card_insert_le _ _)).trans ((Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_image_le.trans w929975) ((Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul w929975 w929975)))) 1).trans w801816)
  have sz : ∀ i, algebraMap F K (y i) ∈ range z := fun i => ⟨_, (e i).symm⟩
  have w456038 : ∀ a ∈ ↑A ∪ range f.coeff, w732326 k z (d * u) (algebraMap F K (c ^ u) * algebraMap F K a) := fun a ha => by rw [← map_mul]; exact (w747348 a ha).up sz
  have w475049 : w732326 k z (d * u + u) (algebraMap F K (c ^ u) * t) := fun O o => by
    rw [← w368920, aeval_eq_sum_range, Finset.mul_sum]
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [Algebra.smul_def, ← mul_assoc]
    have := Finset.mem_range.1 hi
    exact ((w456038 _ (.inr ⟨i, rfl⟩)).mul ((w437390 (k := k) (z := z) 0).pow i)).mono (by omega) O o
  have w327731 : ∀ g ∈ G, w806956 k z (d * u + u) ![g] := fun g hg => w204939.2 ⟨_, (_root_.map_ne_zero _).2 w425015, (w277002.up sz).mono (by omega), by
    simp only [hG, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image₂] at hg
    rcases hg with rfl | ⟨a, h, rfl⟩ | ⟨a, h, a', h', rfl⟩
    · rw [mul_one]; exact (w277002.up sz).mono (by omega)
    · exact w475049.v121055 ((w456038 a (.inl h)).mono (by omega))
    · rw [map_sub]; exact ((w456038 a (.inl h)).v121055 (w456038 a' (.inl h'))).mono (by omega)⟩
  refine ⟨(insert 1 Ξ ×ˢ G ×ˢ G).image fun q => algebraMap F K q.1 * q.2.1 / q.2.2, Finset.card_image_le.trans ?_, fun ξ hξ => ?_, fun O o => ?_⟩
  · rw [Finset.card_product, Finset.card_product, pow_two]
    refine Nat.mul_le_mul ((Finset.card_insert_le _ _).trans (by omega)) ((Nat.mul_le_mul cG cG).trans ?_)
    rw [← pow_add]
    exact w991243.trans (Nat.le_add_left _ _)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hξ
    simp only [Finset.mem_product] at hq
    have a : w806956 k z B ![algebraMap F K q.1] := by
      rcases Finset.mem_insert.1 hq.1 with h | h
      · have : w732326 k z B 1 := fun O _ => by rw [map_one]; exact one_le_pow₀ (w017923 _ _)
        exact w204939.2 ⟨1, one_ne_zero, this,   by rwa [h, map_one, mul_one]⟩
      · obtain ⟨φ, a1, a2, a3⟩ := w204939.1 (w517936 _ h)
        exact w204939.2 ⟨_, (_root_.map_ne_zero _).2 a1, a2.up sz, by rw [← map_mul]; exact a3.up sz⟩
    have b := ((w939172 k K _ _ z z _ _).2.2.2 _ _ ((w939172 k K _ _ z z _ _).2.2.2 _ _ a (w327731 _ hq.2.1)).1 (w327731 _ hq.2.2)).2.1
    exact ((w939172 k K _ (Fin 1) z _ _ _).2.1 b).1 (le_trans (by omega) (Nat.le_self_pow two_ne_zero _))
  · obtain ⟨A', β, h, s, r⟩ := c2 O o
    refine ⟨A', β, h, s.trans ?_, r⟩
    have mG : ∀ g ∈ insert 1 ((fun a => AdjoinSimple.gen F t - algebraMap F F⟮t⟯ a) '' A ∪ image2 (fun a a' => algebraMap F F⟮t⟯ (a - a')) A A),
        algebraMap F⟮t⟯ K g ∈ G := fun g hg => by
      simp only [hG, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image₂]
      rcases hg with rfl | ⟨a, h, rfl⟩ | ⟨a, h, a', h', rfl⟩
      · exact .inl (map_one _)
      · exact .inr (.inl ⟨a, h, rfl⟩)
      · exact .inr (.inr ⟨a, h, a', h', rfl⟩)
    rintro _ ⟨_, ⟨c', h1, g, h2, g', h3, rfl⟩, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(c', algebraMap F⟮t⟯ K g, algebraMap F⟮t⟯ K g'), Finset.mem_product.2 ⟨Finset.mem_insert.2 h1, Finset.mem_product.2 ⟨mG g h2, mG g' h3⟩⟩, ?_⟩)
    rw [map_div₀, map_mul]
    rfl

theorem w225801 (w939172 : w258468.W.w358022) (w130539 : w258468.W.w928547) (w511153 : w258468.W.w696546) (w612241 : w258468.W.w416029) (w231040 : w258468.W.w364452) (eta : w803620.w584885) : w258468.W.w583614 := by
  intro n s B al k K _ _ _ _ z θ T w015032
  obtain ⟨p, p0, pd, hp⟩ := w231040 k K n s z θ T w015032
  obtain ⟨w131407, tb, top, -⟩ := w015032
  obtain ⟨a, b⟩ := v952775 (s + 2) (Nat.le_add_left _ _)
  refine v537254 w939172 w130539 w511153 w612241 eta (F := adjoin k (range (z ∘ Fin.succ))) al (by omega) (by omega) b (y := fun i => ⟨z i.succ, subset_adjoin _ _ ⟨i, rfl⟩⟩) (fun _ => rfl) tb
    (fg_def.2 ⟨_, (finite_range z).insert θ, top⟩) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (transcendental_adjoin_iff.2 ?_) p0 pd hp
  rw [range_comp]
  exact tb.1.transcendental_adjoin fun ⟨i, h⟩ => Fin.succ_ne_zero i h
end w258468.w329800.W
