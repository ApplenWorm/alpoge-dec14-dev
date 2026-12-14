module
public import P.M66245
public import P.M37211
public import P.M81379

public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial w439130.V.w972680
open w439130.w966260.Core (v827334)
open w439130.w966260.w930355 (v721114 w526300 w848758 w856059 w192587 w748342
  w289370 w652168)
open Fintype (card)

private theorem w914967 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w414926 (b : ℕ) : 6 * b ≤ (b + 2) ^ 2 := by
  rcases Nat.lt_or_ge b 2 with h | h <;> nlinarith

private theorem w707339 {a b s : ℕ} (ha : a ≤ b) (hs : s ≤ b) :
    a * s + 3 * a + 3 ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem w343912 {s n g : ℕ} (hs : s ≤ g) (hn : n ≤ g) :
    1 + (s + 1) * n ≤ (g + 2) ^ 2 := by
  nlinarith

private theorem w969902 {a b : ℕ} (h : a ≤ b) : b + a * b ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem w481693 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    ∃ L : ℕ → ℕ, L 0 = g ∧ (∀ k, L (k + 1) = G (L k)) ∧ Monotone L ∧ L 10 ≤ G' g := by
  have w759487 : id ≤ G := fun b => by
    have := w914967 h.1 b
    simp only [id]
    nlinarith
  refine ⟨fun k => G^[k] g, rfl, fun k => Function.iterate_succ_apply' G k g,
    fun i j hij => Function.monotone_iterate_of_id_le w759487 hij g, ?_⟩
  exact (Function.monotone_iterate_of_id_le w759487 (by norm_num : 10 ≤ 99) g).trans (h.2 g)

private theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 a P)
    (hab : a ≤ b) : v992012 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private theorem w069882 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : w596923 a q) (hab : a ≤ b) : w596923 b q :=
  ⟨h.1.trans hab, fun k => w586498 (h.2 k) hab⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : w854558 a y x) (hab : a ≤ b) : w854558 b y x :=
  let ⟨H, h0, hH, hx⟩ := h
  ⟨H, h0, w586498 hH hab, hx⟩

private theorem v686540.mono {g g' : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : v686540 g X y c w)
    (hg : g ≤ g') : v686540 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w968506 (h.size.1 j) hg,
    fun l => w968506 (h.size.2.1 l) hg, fun i => w968506 (h.size.2.2 i) hg⟩

private theorem w231464 {σ : Type} (b : ℕ) : v992012 b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem w191211 {σ : Type} {b : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ b) :
    v992012 b (C m : MvPolynomial σ ℤ) := by
  change v721114 2 b _
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, w289370]
  exact h

private theorem w002415 {σ : Type} (b : ℕ) : v992012 b (1 : MvPolynomial σ ℤ) := by
  have h := w191211 (σ := σ) (b := b) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [map_one] at h

private theorem w524220 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {b : ℕ}
    (h : ∀ i ∈ s, v992012 b (f i)) : v992012 (s.card * b) (∏ i ∈ s, f i) := by
  change v721114 2 _ _
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (w192587 _ _).trans ?_⟩
  · exact (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).1).trans_eq (smul_eq_mul _ _)
  · calc ∏ i ∈ s, w526300 (f i) ≤ ∏ _i ∈ s, 2 ^ b := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * b) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem w423399 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    {r : MvPolynomial σ ℤ} (hp : w596923 a p) (hr : v992012 b r) :
    w596923 (a + b) (p * Polynomial.C r) :=
  ⟨(Polynomial.natDegree_mul_C_le _ _).trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_mul_C]
    exact (w848758 σ 2 a b _ _ le_rfl).2.2.2.1 (hp.2 k) hr⟩

private theorem w599319 {σ : Type} {b : ℕ} {r : MvPolynomial σ ℤ} (hr : v992012 b r) :
    w596923 b (Polynomial.C r) :=
  ⟨by simp, fun k => by
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hr, w231464 b]⟩

private theorem w008342 {σ : Type} {b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : w596923 b q) : w596923 (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := h.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h0 : q.coeff (n + 1) = 0
  · rw [h0, zero_mul]
    exact w231464 _
  · have hn : n + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h0).trans h.1
    have hc : ((n : MvPolynomial σ ℤ) + 1) = C ((n + 1 : ℕ) : ℤ) := by simp
    rw [hc, two_mul]
    exact (w848758 σ 2 b b _ _ le_rfl).2.2.2.1 (h.2 (n + 1))
      (w191211 ((Int.natAbs_natCast _).trans_le (hn.trans Nat.lt_two_pow_self.le)))

private theorem w836320 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (a.eval₂ (rename some).toRingHom (X none)) := by
  set v := fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x)
  have h := Polynomial.hom_eval₂ a (rename some).toRingHom (aeval v).toRingHom (X none)
  have hc : (aeval v).toRingHom.comp (rename some).toRingHom = w021680 c x := by
    ext i <;> simp [w021680, v]
  rw [hc] at h
  simpa [w930919, v] using h.symm

private theorem w038031 {σ : Type} {b : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : w596923 b a) :
    v992012 (3 * b) (a.eval₂ (rename some).toRingHom (X none : MvPolynomial (Option σ) ℤ)) := by
  have hX : ∀ i : σ, v721114 2 1 (X (some i) : MvPolynomial (Option σ) ℤ) := fun i =>
    ⟨by simp [totalDegree_X], by rw [X, w289370]; norm_num⟩
  have w220495 : ∀ k ∈ a.support,
      ((rename some).toRingHom (a.coeff k) * X none ^ k).totalDegree ≤ 3 * b ∧
        w526300 ((rename some).toRingHom (a.coeff k) * X none ^ k) ≤ 2 ^ (2 * b) := by
    intro k hk
    have hk : k ≤ b := (Polynomial.le_natDegree_of_mem_supp k hk).trans h.1
    have hr : v721114 2 (b + b * 1) (rename some (a.coeff k)) := by
      rw [← aeval_X_left_apply (rename some (a.coeff k)), aeval_rename]
      exact (w848758 σ 2 b 1 (a.coeff k) (a.coeff k) le_rfl).2.2.2.2.2 _ _ (h.2 k) hX
    rw [X_pow_eq_monomial]
    refine ⟨(totalDegree_mul _ _).trans ?_, (w748342 _ _).trans ?_⟩
    · have hm := w652168 (Finsupp.single (none : Option σ) k) (1 : ℤ)
      rw [Finsupp.sum_single_index rfl] at hm
      exact (Nat.add_le_add hr.1 hm).trans (by omega)
    · rw [w289370]
      simpa [two_mul] using hr.2
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change v721114 2 _ _
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => (w220495 k hk).1),
    (w856059 _ _).trans ?_⟩
  have hcard : a.support.card ≤ 2 ^ b := by
    refine (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans ?_
    rw [Finset.card_range]
    have := h.1
    have := Nat.lt_two_pow_self (n := b)
    omega
  calc ∑ k ∈ a.support, w526300 ((rename some).toRingHom (a.coeff k) * X none ^ k)
      ≤ ∑ _k ∈ a.support, 2 ^ (2 * b) := Finset.sum_le_sum fun k hk => (w220495 k hk).2
    _ = a.support.card * 2 ^ (2 * b) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ b * 2 ^ (2 * b) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (3 * b) := by rw [← pow_add]; ring_nf

private theorem w722959 {G : ℕ → ℕ} (hR : v074912.v801307 G) (E : w198150) {ι : Type}
    {b : ℕ} {w : ι → E.K} (hw : ∀ l, w854558 b E.y (w l)) {P : MvPolynomial ι ℤ}
    (hP : v992012 b P) : w854558 (G b) E.y (aeval w P) :=
  (hR E b ι).1 w _ hw ⟨P, 1, hP, w002415 b, by simp, by simp⟩

theorem w293407 : w128635 := by
  intro free cover identities tree G G' hlift w727006 deriv generator exchange g X τ γ ι _ _ _ y c w
    hX hs B _ ξ hB w998198 hξ
  classical
  obtain ⟨w395131, w890316, -⟩ := w727006
  obtain ⟨L, w262360, w068228, w898562, w590891⟩ := w481693 hlift g
  have hsq : ∀ k, (L k + 2) ^ 2 ≤ L (k + 1) := fun k => by
    rw [w068228]
    exact w914967 hlift.1 (L k)
  have hsg : X.s ≤ g := by have := hX.card_le; omega
  have w977443 : ∀ k, g ≤ L k := fun k => w262360 ▸ w898562 (Nat.zero_le k)
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have up : ∀ {k x}, w854558 (G (L k)) y x → w854558 (L (k + 1)) y x := fun h => by
    rwa [w068228]
  have mono : ∀ {i j x}, w854558 (L i) y x → i ≤ j → w854558 (L j) y x := fun h hij =>
    w968506 h (w898562 hij)
  have base : ∀ {k x}, w854558 g y x → w854558 (L k) y x := fun h => w968506 h (w977443 _)
  have w081924 : ∀ {k a b}, w854558 (L k) y a → w854558 (L k) y b →
      w854558 (L (k + 1)) y (a + b) := fun ha hb => up (w395131 E _ _ _ ha hb).1
  have hmul : ∀ {k a b}, w854558 (L k) y a → w854558 (L k) y b →
      w854558 (L (k + 1)) y (a * b) := fun ha hb => up (w395131 E _ _ _ ha hb).2.1
  have hinv : ∀ {k a}, w854558 (L k) y a → w854558 (L (k + 1)) y a⁻¹ :=
    fun ha => up (w395131 E _ _ _ ha ha).2.2.2.1
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (L 1) y (m : X.K) := fun m hm => by
    have hT := hX.size.2.2 ⟨0, hs⟩
    have h := (w395131 E g _ _ hT hT).2.2.2.2.2 m hm
    rwa [w068228, w262360]
  have w579418 : ∀ {k}, 1 ≤ k → w854558 (L k) y (0 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 0 (by simp)) hk
  have w313712 : ∀ {k}, 1 ≤ k → w854558 (L k) y (1 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])) hk
  have heval : ∀ {k} {μ : Type} {v : μ → X.K} {P : MvPolynomial μ ℤ},
      (∀ l, w854558 (L k) y (v l)) → v992012 (L k) P → w854558 (L (k + 1)) y (aeval v P) :=
    fun w573381 hP => up (w722959 w890316 E w573381 hP)
  have w974735 : ∀ k, G (L k) = L (k + 1) := fun k => (w068228 k).symm
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hentry, w432456, hT, hη, hrk, w424931, w546134⟩ :=
    tree X hs B ξ hξ
  have w396451 : ∀ β i, w854558 g y (η β i) := fun β i => by
    rcases hentry β i with h | ⟨β', i', h⟩ <;> rw [h]
    exacts [hX.size.2.2 i, w998198 β' i']
  obtain ⟨ϑ, W, w370961, w703229, w939007, hW, hW', w159613, hgen⟩ := generator g X τ γ ι y c w hX
  rw [← w262360, w974735, zero_add] at w370961 w703229
  have hD : ∀ a β i, w854558 (L 2) y (X.D a (η β i)) := by
    intro a β i
    have hc0 : ∀ j, w854558 (L 1) y (X.D a (c j)) := fun j => by
      rw [X.vertical a _ (by rw [hX.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
      exact w579418 le_rfl
    have w857782 : ∀ i, w854558 (L 1) y (X.D a (X.T i)) := fun i => by
      rw [X.dual]
      split_ifs
      exacts [w313712 le_rfl, w579418 le_rfl]
    exact up (deriv (L 1) X τ γ ι y c w (X.D a) (hX.mono (w977443 1)) hc0 w857782 _ (base (w396451 β i)))
  have w463900 : ∀ β, w854558 (L 5) y (w693344 X.D (η β)) := fun β =>
    up ((w890316 E (L 4) (Fin X.s)).2 (Matrix.of fun a i => X.D a (η β i) / η β i)
      (by rw [Fintype.card_fin]; exact hsg.trans (w977443 4)) fun a i => by
        rw [Matrix.of_apply, div_eq_mul_inv]
        exact hmul (mono (hD a β i) (by norm_num)) (hinv (base (w396451 β i))))
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), v992012 (L 1) P ∧
      n ≠ 0 ∧ m ≠ 0 ∧ w854558 (L 3) y n ∧ w854558 (L 3) y m ∧ (β ≠ root →
        w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
        w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) P) = n ∧
        w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) P) = m ∧
        w693344 X.D (η (par β)) * η (par β) (pos β) * n =
          -(w693344 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, w231464 _, one_ne_zero, one_ne_zero, w313712 (by norm_num),
        w313712 (by norm_num), fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hX (η β) (η (par β)) (pos β)
        (fun i => ⟨w396451 β i, w396451 (par β) i⟩) (hη β).1 (hη (par β)).1 (w424931 β h).2
      rw [← w262360, w974735, zero_add] at hPb
      have w379370 : ∀ l, w854558 (L 2) y
          (Sum.elim c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) l) := by
        rintro (j | _ | i)
        exacts [base (hX.size.1 j), base (w396451 _ _), base (w396451 _ _)]
      have hd : ∀ i, v992012 (L 2) (pderiv i P) := fun i => by
        refine w586498 ((w848758 _ 2 (L 1) (L 1) P P le_rfl).2.2.2.2.1 i hPb) ?_
        have : 6 * L 1 ≤ L 2 := (w414926 _).trans (hsq 1)
        omega
      refine ⟨P, _, _, hPb, h1, h2, ?_, ?_, fun _ => ⟨h0, rfl, rfl, h3⟩⟩ <;>
        rw [w276559] <;> exact heval w379370 (hd _)
  choose P du w069959 hPb w496664 w561340 w754564 w836268 hP using hex
  have w109433 : w854558 (L 3) y (w930919 c X.T ϑ (Polynomial.derivative W)) := by
    rw [w836320]
    refine heval (fun o => ?_) (w586498 (w038031 (w008342 w703229))
      (by rw [← mul_assoc]; exact (w414926 _).trans (hsq 1)))
    rcases o with _ | j | i
    exacts [mono w370961 (by norm_num), base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨a₀, w519931, ha₀, ha₀', hsub, w555764, w522617⟩ : ∃ a₀ w519931 : X.K, a₀ ≠ 0 ∧ w519931 ≠ 0 ∧
      a₀ - w519931 = ϑ ∧ w854558 (L 2) y a₀ ∧ w854558 (L 2) y w519931 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], w313712 (by norm_num),
        w313712 (by norm_num)⟩
    · refine ⟨ϑ + ϑ, ϑ, ?_, h, by ring, w081924 w370961 w370961, mono w370961 (by norm_num)⟩
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero h
  let E₀ : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => w693344 X.D (η β)) ∪ Finset.univ.image du ∪
    Finset.univ.image w069959 ∪ {w930919 c X.T ϑ (Polynomial.derivative W), a₀, w519931}
  have w636585 : ∀ x ∈ E₀, x ≠ 0 ∧ w854558 (L 5) y x := by
    intro x hx
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    exacts [⟨(hη p.1).2.1 p.2, base (w396451 _ _)⟩, ⟨(hη β).1, w463900 β⟩,
      ⟨w496664 β, mono (w754564 β) (by norm_num)⟩, ⟨w561340 β, mono (w836268 β) (by norm_num)⟩,
      ⟨hW', mono w109433 (by norm_num)⟩, ⟨ha₀, mono w555764 (by norm_num)⟩,
      ⟨ha₀', mono w522617 (by norm_num)⟩]
  have w934177 : card B' ≤ L 1 := by
    have h0 := hsq 0
    rw [w262360] at h0
    exact hcard.trans ((w343912 hsg hB).trans h0)
  have w380750 : E₀.card ≤ L 2 := by
    have h : E₀.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_le_three)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
            exact Finset.card_image_le.trans (by simp)
        · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    have hsL : X.s ≤ L 1 := hsg.trans (w977443 1)
    have : card B' * X.s + 3 * card B' + 3 ≤ L 2 := (w707339 w934177 hsL).trans (hsq 1)
    omega
  let F₀ : Finset X.K := E₀ ∪ E₀.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ w854558 (L 6) y x ∧ x⁻¹ ∈ F₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(w636585 x h).1, mono (w636585 x h).2 (by norm_num),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (w636585 z hz).1, hinv (w636585 z hz).2, ?_⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hz
  have w393691 : F₀.card ≤ L 3 :=
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)).trans (by
      have : 6 * L 2 ≤ L 3 := (w414926 (L 2)).trans (hsq 2)
      omega)
  have w407336 : ∀ x, x ∈ E₀ → x ∈ F₀ := fun x hx => Finset.mem_union_left _ hx
  have hrep : ∀ f : F₀, ∃ q a, v992012 (L 7) q ∧ w596923 (L 7) a ∧ w021680 c X.T q ≠ 0 ∧
      w021680 c X.T q * f.1 = w930919 c X.T ϑ a := fun f => by
    rw [← w974735]
    exact hgen (L 6) (w977443 6) f.1 (hF₀ f.1 f.2).2.1
  choose q num hqb w121014 hq hnum using hrep
  have w571049 : F₀.card ≤ L 7 := w393691.trans (w898562 (by norm_num))
  let dl : MvPolynomial (γ ⊕ Fin X.s) ℤ := ∏ f : F₀, q f
  have w516297 : v992012 (L 8) dl := by
    refine w586498 (w524220 _ _ fun f _ => hqb f) ?_
    rw [Finset.card_univ, Fintype.card_coe]
    have : L 7 + F₀.card * L 7 ≤ L 8 := (w969902 w571049).trans (hsq 7)
    omega
  have w487927 : w021680 c X.T dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hq f
  have w730356 : ∀ p r, w930919 c X.T ϑ (p * Polynomial.C r) =
      w930919 c X.T ϑ p * w021680 c X.T r := fun p r => by
    simp only [w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have w065205 : ∀ f : F₀, ∃ p, w596923 (L 8) p ∧
      w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    intro f
    refine ⟨num f * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g), w069882
      (w423399 (w121014 f) (w524220 _ _ fun g _ => hqb g)) ?_, ?_⟩
    · have : (Finset.univ.erase f).card ≤ L 7 := Finset.card_erase_le.trans
        (by rw [Finset.card_univ, Fintype.card_coe]; exact w571049)
      exact (w969902 this).trans (hsq 7)
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), w730356, ← hnum,
        map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = w021680 c X.T dl ∨ x = (w021680 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h =>
      (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  have w406747 : w854558 (L 9) y (w021680 c X.T dl) := by
    rw [w276559]
    refine heval (fun l => ?_) w516297
    rcases l with j | i
    exacts [base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨F, w584841, w250628, w103686, hF0, w515877, w165002⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (w021680 c X.T dl)⁻¹ ∈ F ∧
      (∀ x ∈ F, x ∈ F₀ ∨ x = w021680 c X.T dl ∨ x = (w021680 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases,
      ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      exacts [(hF₀ x h).1, w487927, inv_ne_zero w487927]
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.2
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hFs : ∀ x ∈ F, w854558 (L 10) y x := fun x hx => by
    rcases w103686 x hx with h | rfl | rfl
    exacts [mono (hF₀ x h).2.1 (by norm_num), mono w406747 (by norm_num), hinv w406747]
  have w298783 : ∀ f : F, ∃ p, w596923 (L 9) p ∧ w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    intro f
    rcases w103686 f.1 f.2 with h | h | h
    · obtain ⟨p, hpb, hp⟩ := w065205 ⟨f.1, h⟩
      exact ⟨p, w069882 hpb (w898562 (by norm_num)), hp⟩
    · refine ⟨Polynomial.C (dl * dl), w599319 (w586498
        ((w848758 _ 2 (L 8) (L 8) dl dl le_rfl).2.2.2.1 w516297 w516297) ?_), ?_⟩
      · have : 6 * L 8 ≤ L 9 := (w414926 (L 8)).trans (hsq 8)
        omega
      · rw [h, w930919, Polynomial.eval₂_C, map_mul]
    · refine ⟨Polynomial.C 1, w599319 (w002415 _), ?_⟩
      rw [h, mul_inv_cancel₀ w487927, w930919, Polynomial.eval₂_C, map_one]
  choose el w478883 w298783 using w298783
  have w049169 : ∀ x, ((((∃ p : B' × Fin X.s, η p.1 p.2 = x) ∨ ∃ β, w693344 X.D (η β) = x) ∨
      ∃ β, du β = x) ∨ ∃ β, w069959 β = x) → x ∈ F₀ := by
    intro x hx
    refine w407336 _ ?_
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl hx
  have w533116 : ∀ β i, η β i ∈ F₀ := fun β i => w049169 _ (Or.inl (Or.inl (Or.inl ⟨(β, i), rfl⟩)))
  have w807409 : ∀ β, (w693344 X.D (η β))⁻¹ ∈ F₀ := fun β =>
    (hF₀ _ (w049169 _ (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))).2.2
  have w222514 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (w049169 _ (Or.inl (Or.inr ⟨β, rfl⟩)))).2.2
  have w381798 : ∀ β, (w069959 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (w049169 _ (Or.inr ⟨β, rfl⟩))).2.2
  have w044787 : (w930919 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (w407336 _ (by simp [E₀]))).2.2
  have w714634 : a₀ ∈ F₀ := w407336 _ (by simp [E₀])
  have w251055 : w519931 ∈ F₀ := w407336 _ (by simp [E₀])
  let 𝓜 : v827334 γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, w515877 f.1 f.2⟩
      fr := fun β i => ⟨η β i, w584841 _ (w533116 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, w584841 _ (w222514 β)⟩
      u' := fun β => ⟨(w069959 β)⁻¹, w584841 _ (w381798 β)⟩
      w353116 := fun β => ⟨(w693344 X.D (η β))⁻¹, w584841 _ (w807409 β)⟩
      monic := ⟨w939007, fun _ => Polynomial.monic_X⟩
      w768924 := fun β => (hη β).2.2
      w947049 := hrk
      step := fun β h => ⟨(w424931 β h).1, fun i hi => Subtype.ext ((w424931 β h).2 i hi)⟩ }
  let e : {x // x ∈ F} := ⟨_, w584841 _ w044787⟩
  have w759487 : v359278 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2),
      fun i => congrFun w432456 i, ?_, ?_⟩
    · change (w693344 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [w432456]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, w015394 (hη β).1 (hη (par β)).1 (w496664 β) (w561340 β) h3⟩
      · change (du β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (w496664 β)
      · change (w069959 β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (w561340 β)
  have w275217 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hX.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S)
      (v' : {x // x ∈ F} → S), w094771 (v064536 c) c' → IsUnit (w021680 c' T' 𝓜.dl) →
      w930919 c' T' Θ 𝓜.W = 0 → (∀ f, w021680 c' T' 𝓜.dl * v' f = w930919 c' T' Θ (𝓜.el f)) →
      w094771 (v064536 (w159130 c X.T ϑ Subtype.val)) (w159130 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c
      X.T ϑ Subtype.val c' T' Θ v' w939007 w159613 hW w298783
      (free X.K X.κ γ (Fin X.s) c X.T w275217 X.basis.1 S c' T' hc') hunit hΘ hv'
  let w537118 : {x // x ∈ F} := ⟨a₀, w584841 _ w714634⟩
  let sa' : {x // x ∈ F} := ⟨w519931, w584841 _ w251055⟩
  let w582664 : {x // x ∈ F} := ⟨(w021680 c X.T dl)⁻¹, w250628⟩
  have hG' : ∀ {k}, k ≤ 10 → L k ≤ G' g := fun hk => (w898562 hk).trans w590891
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val,
    ⟨?_, w586498 w516297 (hG' (by norm_num)), w069882 w703229 (hG' (by norm_num)),
      fun f => w069882 (w478883 f) (hG' (by norm_num)),
      fun β => w586498 (hPb β) (hG' (by norm_num))⟩,
    w968506 w370961 (hG' (by norm_num)), fun f => w968506 (hFs f.1 f.2) w590891,
    ?_, ?_, w487927, hW, w298783, ?_, ?_⟩
  · rw [Fintype.card_coe]
    have := hX.card_le
    have h3 : L 3 ≤ L 9 := w898562 (by norm_num)
    have h1 : L 1 ≤ L 9 := w898562 (by norm_num)
    have hg : g ≤ L 9 := w977443 9
    have : 6 * L 9 ≤ L 10 := (w414926 (L 9)).trans (hsq 9)
    have := hG' (le_refl 10)
    omega
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') w759487
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨w537118, sa', w582664, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have w577065 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := w577065 (MvPolynomial.X (Sum.inr (some w537118)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [v064536, RingHom.mem_ker, map_sub, aeval_X, w159130, Sum.elim_inr,
          Option.elim_some, Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := w577065 (MvPolynomial.X (Sum.inr (some w582664)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [v064536, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename,
        w159130, Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← w276559]
      exact sub_eq_zero.2 (inv_mul_cancel₀ w487927))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130, Sum.elim_inr,
      Sum.elim_comp_inl, Option.elim_some, Option.elim_none, ← w276559] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' w577065 w759487).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := w546134 β
    exact ⟨β', π, h⟩

end w439130.V.w618655.Field
