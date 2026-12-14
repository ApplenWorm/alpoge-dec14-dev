module
public import P.M34581
public import P.M23946

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open NumberField Height MvPolynomial Module w439130.V.v878938 w313156 System
open Fintype (card)

private theorem w498248 {ι : Type} (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  have hQ : ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs =
      ∑ a ∈ Q.support, (Q.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem w143759 {ι : Type} (s : ι →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h <;> simp [h]

private theorem w522420 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (c : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (hc : c.natAbs ≤ 2 ^ g) : v992012 g (monomial s c) :=
  ⟨(totalDegree_monomial_le s c).trans hs, by rwa [w143759]⟩

private theorem w413603 {ι : Type} {g : ℕ} (s t : ι →₀ ℕ) (c d : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (ht : (t.sum fun _ e => e) ≤ g)
    (hcd : c.natAbs + d.natAbs ≤ 2 ^ g) : v992012 g (monomial s c + monomial t d) := by
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · exact (totalDegree_monomial_le s c).trans hs
  · exact (totalDegree_monomial_le t d).trans ht
  · refine (w498248 _ _).trans ?_
    rwa [w143759, w143759]

private theorem w903527 {ι τ : Type} {g : ℕ} (e : ι ≃ τ) {P : MvPolynomial ι ℤ}
    (hP : v992012 g P) : v992012 g (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective e.injective hab]
  simpa only [coeff_rename_mapDomain _ e.injective] using hP.2

private theorem w010845 {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n g : ℕ}
    {P : MvPolynomial ι ℤ} (hP : v721114 β n P) (hι : card ι ≤ n) (hng : n ≤ g)
    (hg : (n + 1) ^ (n + 1) ≤ 2 ^ g) : v992012 g P := by
  classical
  refine ⟨hP.2.1.trans hng, ?_⟩
  have w795580 : ∀ a ∈ P.support, ∀ i, a i ≤ n := fun a ha i =>
    ((Finsupp.le_degree i a).trans (le_totalDegree ha)).trans hP.2.1
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩)
            (fun _ _ => Finset.mem_univ _) fun a ha b hb hab => Finsupp.ext fun i => ?_
          have h := congrArg Fin.val (congr_fun hab i)
          simp only at h
          rwa [min_eq_left (w795580 a ha i), min_eq_left (w795580 b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (Nat.succ_pos n) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n :=
        Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (Nat.le_succ n)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ 2 ^ g := hg

private theorem w228569 {ι : Type} {g : ℕ} (hg : 2 ≤ g) (a b : ι) {c : ℕ}
    (hc : c ≤ 2) : v992012 g (X a + C (c : ℤ) * X b) := by
  have h : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [C_mul_X_eq_monomial]
  exact w413603 _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)

private theorem w793092 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    v992012 g (X a - 1 : MvPolynomial ι ℤ) := by
  have h : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [sub_eq_add_neg, ← C_1, ← C_neg, C_apply]
  exact w413603 _ _ _ _ (by simp; omega) (by simp) (by simp; omega)

private theorem w721313 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    v992012 g (X a : MvPolynomial ι ℤ) :=
  w522420 _ _ (by simp; omega) (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)

private theorem w191211 {ι : Type} {g : ℕ} {c : ℕ} (hc : c ≤ 2 ^ g) :
    v992012 g (C (c : ℤ) : MvPolynomial ι ℤ) := by
  rw [C_apply]
  exact w522420 _ _ (by simp) (by simpa using hc)

private theorem w207920 {V F : Type} [Fintype V] [Field F]
    (w y : V → F) (a : V) : ∑ l, w l * aeval y (pderiv l (X a : MvPolynomial V ℤ)) = w a := by
  classical
  rw [Finset.sum_eq_single a (fun l _ hl => by rw [pderiv_X_of_ne hl.symm, map_zero, mul_zero])
    fun h => absurd (Finset.mem_univ a) h, pderiv_X_self, map_one, mul_one]

private theorem w140807 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 * (b + 1) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h : b + 1 ≤ (b + 2) ^ b := Nat.lt_pow_self (by omega)
  calc (b + 2) ^ 2 * (b + 1) ≤ (b + 2) ^ 2 * (b + 2) ^ b := Nat.mul_le_mul_left _ h
    _ = (b + 2) ^ (b + 2) := by ring

private theorem v159485 {G G' : ℕ → ℕ} (hL : Lift G G') {k n : ℕ} (hk : k ≤ n) (d : ℕ) :
    G k * d + G (G n + d) ≤ G' (n + d) := by
  have hG := hL.1
  have h1 : G k ≤ G (n + d) := hG.1 (by omega)
  have h2 : G n ≤ G (n + d) := hG.1 (by omega)
  have h3 : d ≤ G (n + d) := by nlinarith [w140807 hG (n + d)]
  have h4 := w140807 hG (G (n + d))
  have h5 : G (G n + d) ≤ G (G (G (n + d))) := hG.1 (by nlinarith)
  have w911673 : G (G (n + d)) ≤ G (G (G (n + d))) := hG.1 (by nlinarith)
  have h7 := w140807 hG (G (G (G (n + d))))
  have w376869 : G k * d ≤ G (n + d) * G (n + d) := Nat.mul_le_mul h1 h3
  have w004267 : G^[4] (n + d) ≤ G^[99] (n + d) :=
    hG.1.monotone_iterate_of_le_map (by nlinarith [w140807 hG (n + d)]) (by norm_num)
  calc G k * d + G (G n + d) ≤ G (G (G (G (n + d)))) := by nlinarith
    _ = G^[4] (n + d) := rfl
    _ ≤ G' (n + d) := w004267.trans (hL.2 _)

private theorem w986450 {G G' : ℕ → ℕ} (hL : Lift G G') (n : ℕ) : G (G (G n)) ≤ G' n :=
  (hL.1.1.monotone_iterate_of_le_map (by nlinarith [w140807 hL.1 n])
    (by norm_num : 3 ≤ 99)).trans (hL.2 n)

private theorem w209162 {ι B F : Type} [Finite ι] [Fintype B] [Field F]
    [NumberField F] (β : ι → B) (x : ι → F)
    (hx : ∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) (l : ι) :
    logHeight₁ (x l) ≤ ∑ b, w485692 β x b := by
  classical
  have := Fintype.ofFinite ι
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine w078653 ι B F β x 1 ![1, x l] rfl (fun j => ?_) hx
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr ⟨l, rfl⟩

private abbrev w757482 (S : System) (lead : S.B → S.σ) : Type :=
  {s : S.σ // ¬lead (S.β (.inl s)) ≠ s}

private def w547824 (S : System) (lead : S.B → S.σ) :
    S.σ ⊕ S.ν ≃ S.v810589 lead ⊕ (w757482 S lead ⊕ S.ν) :=
  (Equiv.sumCongr (Equiv.sumCompl fun s => lead (S.β (.inl s)) ≠ s).symm (Equiv.refl S.ν)).trans
    (Equiv.sumAssoc _ _ _)

private theorem w591993 (S : System) (lead : S.B → S.σ) (t : S.v810589 lead) :
    (w547824 S lead).symm (.inl t) = .inl t.1 := by
  simp [w547824]

private theorem w575497 (S : System) (lead : S.B → S.σ) (s : w757482 S lead) :
    (w547824 S lead).symm (.inr (.inl s)) = .inl s.1 := by
  simp [w547824]

private theorem w531919 (S : System) (lead : S.B → S.σ) (j : S.ν) :
    w547824 S lead (.inr j) = .inr (.inr j) := by
  simp [w547824]

private def w297194 (S : System) (lead : S.B → S.σ) :
    w757482 S lead ⊕ S.ν → MvPolynomial (S.v810589 lead ⊕ (w757482 S lead ⊕ S.ν)) ℤ :=
  Sum.elim (fun s => X (.inr (.inl s)) - 1) fun i => rename (w547824 S lead) (S.ρ i)

private theorem w476602 (S : System) (lead : S.B → S.σ) {F : Type} [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.v724991 x v) (hN : S.w192684 lead x) :
    v732650 (w297194 S lead) (x ∘ (w547824 S lead).symm)
      fun s => v s.1 ∘ (w547824 S lead).symm := by
  classical
  obtain ⟨h0, w557112, w573381, hsum⟩ := h
  set e := w547824 S lead with he
  have heval : ∀ P : MvPolynomial (S.σ ⊕ S.ν) ℤ, aeval (x ∘ e.symm) (rename e P) = aeval x P :=
    fun P => by rw [aeval_rename]; simp [Function.comp_def]
  have w349004 : ∀ (l : S.σ ⊕ S.ν) (P : MvPolynomial (S.σ ⊕ S.ν) ℤ),
      aeval (x ∘ e.symm) (pderiv (e l) (rename e P)) = aeval x (pderiv l P) :=
    fun l P => by rw [pderiv_rename e.injective, heval]
  have hlead : ∀ s : w757482 S lead, x (.inl s.1) = 1 := fun s => by
    have h1 := hN.2 s.1
    rwa [not_not.mp s.2] at h1
  refine ⟨?_, ?_, fun s t => ?_, ?_⟩
  · rintro (s | i)
    · simp [w297194, he, w575497, hlead]
    · simp only [w297194, Sum.elim_inr, ← he, heval, h0]
  · set M := Matrix.of fun i j : w757482 S lead ⊕ S.ν =>
      aeval (x ∘ e.symm) (pderiv (.inr j) (w297194 S lead i))
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s j
      simp [M, Matrix.toBlocks₁₂, w297194, pderiv_X]
    have w206190 : M.toBlocks₁₁ = 1 := by
      ext s s'
      by_cases hs : s = s'
      · subst hs
        simp [M, Matrix.toBlocks₁₁, w297194]
      · simp [M, Matrix.toBlocks₁₁, w297194, hs]
    have w209487 : M.toBlocks₂₂ = Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, w297194, Sum.elim_inr]
      rw [← w531919 S lead j, w349004]
    change M.det ≠ 0
    rw [← Matrix.fromBlocks_toBlocks M, h12, w206190, w209487, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact w557112
  · change v s.1 (e.symm (.inl t)) = _
    rw [he, w591993, w573381]
    by_cases hst : s = t
    · simp [hst]
    · have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hst']
  · rintro s (s' | i)
    · simp only [w297194, Sum.elim_inl, map_sub, pderiv_one, sub_zero, Function.comp_apply]
      rw [w207920 (fun l => v s.1 (e.symm l)), he, w575497, w573381]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hss
      have h2 := s.2
      rw [hss] at h2
      exact h2 (not_not.mp s'.2)
    · simp only [w297194, Sum.elim_inr]
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, ← he, w349004]
      exact hsum s.1 i

open Classical in
private def w911957 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then 1 else X (e m.2.1)

open Classical in
private def w924234 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then C ((m.2.2 : ℕ) : ℤ) else X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1)

private def w988086 {ι F : Type} [Field F] (x : ι → F) (m : ι × ι × Fin 3) : F :=
  x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F)

private def w019427 {σ ι F : Type} [Field F] (x : ι → F) (v : σ → ι → F) (s : σ)
    (m : ι × ι × Fin 3) : F :=
  (v s m.1 * x m.2.1 - x m.1 * v s m.2.1) / x m.2.1 ^ 2

private theorem w078165 {ι V F : Type} [Field F] {g : ℕ} (hg : 2 ≤ g) (e : ι ≃ V)
    (x : ι → F) (m : ι × ι × Fin 3) : v992012 g (w924234 e x m) ∧ v992012 g (w911957 e x m) := by
  have hc : (m.2.2 : ℕ) ≤ 2 := Nat.le_of_lt_succ m.2.2.isLt
  have h2 : 2 ≤ 2 ^ g := hg.trans Nat.lt_two_pow_self.le
  unfold w924234 w911957
  split_ifs
  · refine ⟨w191211 (hc.trans h2), ?_⟩
    simpa using w191211 (ι := V) (c := 1) (h2.trans' (by norm_num))
  · exact ⟨w228569 hg _ _ hc, w721313 (by omega) _⟩

private theorem w330971 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F)
    (m : ι × ι × Fin 3) : aeval (x ∘ e.symm) (w911957 e x m) ≠ 0 ∧
      aeval (x ∘ e.symm) (w911957 e x m) * w988086 x m =
        aeval (x ∘ e.symm) (w924234 e x m) := by
  unfold w911957 w924234 w988086
  split_ifs with h
  · simp [h]
  · refine ⟨by simpa using h, ?_⟩
    simp
    field_simp

private theorem w290366 {σ ι V F : Type} [Fintype V] [Field F] (e : ι ≃ V) (x : ι → F)
    (v : σ → ι → F) (s : σ) (m : ι × ι × Fin 3) :
    aeval (x ∘ e.symm) (w911957 e x m) * w019427 x v s m =
      ∑ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm) (pderiv l (w924234 e x m)) -
        aeval (x ∘ e.symm) (pderiv l (w911957 e x m)) * w988086 x m) := by
  unfold w911957 w924234 w988086 w019427
  split_ifs with h
  · simp [h]
  · have key : ∀ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm)
          (pderiv l (X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1))) -
          aeval (x ∘ e.symm) (pderiv l (X (e m.2.1))) * (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) =
        (v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.1))) +
          (((m.2.2 : ℕ) : F) - (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) *
            ((v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.2.1)))) := fun l => by
      rw [map_add, pderiv_C_mul, map_add, map_mul, aeval_C]
      simp only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast]
      ring
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, ← Finset.mul_sum,
      w207920, w207920]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, aeval_X]
    field_simp
    ring

theorem w942175 : w065694 := by
  intro euler G G' hL quot w683356 w475112 S lead n hl hn w740289 F _ _ x v hyp hN
  classical
  have hG := hL.1
  have hc := w140807 hG n
  set e := w547824 S lead with he
  have hng : n ≤ G n := by nlinarith
  have hg2 : 2 ≤ G n := by nlinarith
  have w462571 : (n + 1) ^ (n + 1) ≤ 2 ^ G n :=
    calc (n + 1) ^ (n + 1) ≤ (n + 2) ^ (n + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G n := hG.2 n
      _ ≤ 2 ^ G n := Nat.lt_two_pow_self.le
  have hcard : card (S.v810589 lead ⊕ (w757482 S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ G n := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul hn hn]
  have hρ : ∀ i, v992012 (G n) (w297194 S lead i) := by
    rintro (s | i)
    · exact w793092 (by omega) _
    · exact w903527 e (w010845 (w740289 i) hn hng w462571)
  rcases quot (G n) (S.v810589 lead) (w757482 S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (w297194 S lead) (w924234 e x) (w911957 e x) hcard hρ (w078165 hg2 e x) F
    (x ∘ e.symm) (fun s => v s.1 ∘ e.symm) (w988086 x) (w019427 x fun s => v s.1)
    (w476602 S lead x v hyp hN) (w330971 e x) (fun s => w290366 e x _ s)
    with hex | hfr
  · left
    have hx : (x ∘ e.symm) ∘ Sum.inl = fun t : S.v810589 lead => x (.inl t) := by
      ext t
      simp [he, w591993]
    rw [hx] at hex
    have hσ : card S.σ ≤ G (G n) := by
      have h1 := hn
      rw [Fintype.card_sum] at h1
      nlinarith [w140807 hG (G n)]
    have hle := w986450 hL n
    obtain ⟨H, hH, hHs, w708344⟩ := w475112 S lead (G (G n)) hl hσ F x hN hex
    exact ⟨H, hH, ⟨hHs.1, hHs.2.1.trans hle, fun α => (hHs.2.2 α).trans hle⟩, w708344⟩
  · right
    obtain ⟨a, b, ha, hb, w618899⟩ := w683356 S lead hl F x v hyp hN
    let idx : S.Frame → S.v810589 lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have w596599 : w449595 (S.w105166 lead x v) (S.w794167 lead x) a b ≤
        (1 / (G n + 1) : ℝ) * ∑ l, logHeight₁ ((x ∘ e.symm) l) +
          G (G n + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
      hfr (fun w => idx (a w)) (fun w => idx (b w)) ha hb
    have w313712 : ∀ l, x l ≠ 0 → ∃ l', S.β l' = S.β l ∧ x l' = 1 := by
      intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hN.2 s⟩
      · simp only [not_exists] at hs
        exact absurd (euler S F x v hyp l hs) hxl
    have w404670 : 0 ≤ ∑ b, w485692 S.β x b :=
      Finset.sum_nonneg fun b _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ e.symm) l) ≤
        card (S.σ ⊕ S.ν) * ∑ b, w485692 S.β x b := by
      calc ∑ l, logHeight₁ ((x ∘ e.symm) l) = ∑ l, logHeight₁ (x l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, ∑ b, w485692 S.β x b :=
            Finset.sum_le_sum fun l _ => w209162 S.β x w313712 l
        _ = card (S.σ ⊕ S.ν) * ∑ b, w485692 S.β x b := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hε : (1 / (G n + 1) : ℝ) * ∑ l, logHeight₁ ((x ∘ e.symm) l) ≤
        1 / (n + 1) * ∑ b, w485692 S.β x b := by
      have hgn : ((n + 1) * card (S.σ ⊕ S.ν) : ℝ) ≤ G n + 1 := by
        exact_mod_cast (by nlinarith : (n + 1) * card (S.σ ⊕ S.ν) ≤ G n + 1)
      calc (1 / (G n + 1) : ℝ) * ∑ l, logHeight₁ ((x ∘ e.symm) l)
          ≤ 1 / (G n + 1) * (card (S.σ ⊕ S.ν) * ∑ b, w485692 S.β x b) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = card (S.σ ⊕ S.ν) / (G n + 1) * ∑ b, w485692 S.β x b := by ring
        _ ≤ 1 / (n + 1) * ∑ b, w485692 S.β x b := by
            refine mul_le_mul_of_nonneg_right ?_ w404670
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have w262360 : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero (K := F)))
    have hC : ((G (card (S.σ ⊕ S.ν)) * finrank ℚ F + G (G n + finrank ℚ F) : ℕ) : ℝ) ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast v159485 hL hn _
    push_cast at hC
    have hCD := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have hD : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G (card (S.σ ⊕ S.ν)) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    simp only [System.rhs]
    linarith

end w439130.V.w618655.w798481
