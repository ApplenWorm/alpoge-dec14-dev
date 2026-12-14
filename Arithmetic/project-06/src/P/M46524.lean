import P.M39943

noncomputable section
namespace w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero D

variable {R : Type} [CommRing R]

private def w628825 (d : ℕ) (p : R[X][X]) (e : ℤ) : Prop :=
  ∀ b, p.coeff b ≠ 0 → ((p.coeff b).natDegree : ℤ) + d * b ≤ e

private lemma w628825.mono {d : ℕ} {p : R[X][X]} {e e' : ℤ} (h : w628825 d p e) (he : e ≤ e') :
    w628825 d p e' := fun b hb => (h b hb).trans he

private lemma w670816 (d : ℕ) (e : ℤ) : w628825 d (0 : R[X][X]) e := fun b hb => by
  simp at hb

private lemma w628825.add {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : w628825 d p e) (hq : w628825 d q e) :
    w628825 d (p + q) e := by
  intro b hb
  rw [coeff_add] at hb ⊢
  by_cases h1 : p.coeff b = 0
  · rw [h1, zero_add] at hb ⊢
    exact hq b hb
  by_cases h2 : q.coeff b = 0
  · rw [h2, add_zero] at hb ⊢
    exact hp b hb
  have w860464 := hp b h1
  have h2' := hq b h2
  rcases le_max_iff.mp (natDegree_add_le (p.coeff b) (q.coeff b)) with h | h
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (p.coeff b).natDegree := by exact_mod_cast h
    linarith
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (q.coeff b).natDegree := by exact_mod_cast h
    linarith

private lemma w628825.v480196 {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : w628825 d p e) : w628825 d (-p) e := by
  intro b hb
  rw [coeff_neg, neg_ne_zero] at hb
  rw [coeff_neg, natDegree_neg]
  exact hp b hb

private lemma w628825.v121055 {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : w628825 d p e) (hq : w628825 d q e) :
    w628825 d (p - q) e := by
  rw [sub_eq_add_neg]
  exact hp.add hq.v480196

private lemma w278837 {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ℤ) (h0 : 0 ≤ n)
    (h : ∀ i ∈ s, ((f i).natDegree : ℤ) ≤ n) : ((∑ i ∈ s, f i).natDegree : ℤ) ≤ n := by
  have := natDegree_sum_le_of_forall_le s f (n := n.toNat) fun i hi => by
    have := h i hi
    omega
  omega

private lemma w628825.mul {d : ℕ} {p q : R[X][X]} {e f : ℤ} (hp : w628825 d p e) (hq : w628825 d q f) :
    w628825 d (p * q) (e + f) := by
  intro b hb
  rw [coeff_mul] at hb ⊢
  obtain ⟨x, hx, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hxb := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hx1 := hp _ (left_ne_zero_of_mul w713276)
  have hx2 := hq _ (right_ne_zero_of_mul w713276)
  have hdx : (d : ℤ) * b = d * x.1 + d * x.2 := by rw [← hxb]; push_cast; ring
  have hpos : 0 ≤ e + f - d * b := by
    have := (p.coeff x.1).natDegree.cast_nonneg (α := ℤ)
    have := (q.coeff x.2).natDegree.cast_nonneg (α := ℤ)
    linarith
  have key := w278837 (Finset.HasAntidiagonal.antidiagonal b)
    (fun y : ℕ × ℕ => p.coeff y.1 * q.coeff y.2) (e + f - d * b) hpos fun y hy => by
    have hyb := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    by_cases h : p.coeff y.1 * q.coeff y.2 = 0
    · rw [h, natDegree_zero]
      exact_mod_cast hpos
    · have hy1 := hp _ (left_ne_zero_of_mul h)
      have hy2 := hq _ (right_ne_zero_of_mul h)
      have hdy : (d : ℤ) * b = d * y.1 + d * y.2 := by rw [← hyb]; push_cast; ring
      have hm : ((p.coeff y.1 * q.coeff y.2).natDegree : ℤ) ≤
          (p.coeff y.1).natDegree + (q.coeff y.2).natDegree := by
        exact_mod_cast natDegree_mul_le
      linarith
  linarith

private lemma w188410 (d : ℕ) (c : R[X]) (e : ℤ) (h : c ≠ 0 → (c.natDegree : ℤ) ≤ e) :
    w628825 d (C c) e := by
  intro b hb
  rw [coeff_C] at hb ⊢
  split_ifs at hb ⊢ with w055743
  · subst w055743
    simpa using h hb
  · exact absurd rfl hb

private lemma w405037 (d n : ℕ) : w628825 d ((X : R[X][X]) ^ n) (d * n) := by
  intro b hb
  rw [coeff_X_pow] at hb ⊢
  split_ifs at hb ⊢ with w872332
  · subst w872332
    simp
  · exact absurd rfl hb

private lemma w578025 (d : ℕ) : w628825 d (X : R[X][X]) d := by
  simpa using w405037 (R := R) d 1

private lemma w837816 {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ℤ)
    (h : ∀ i ∈ s, w628825 d (f i) e) : w628825 d (∑ i ∈ s, f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w670816 d e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma w614561 {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ι → ℤ)
    (h : ∀ i ∈ s, w628825 d (f i) (e i)) : w628825 d (∏ i ∈ s, f i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using w405037 (R := R) d 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma w628825.v566596 {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : w628825 d p e) (u : ℤˣ) :
    w628825 d (u • p) e := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simpa using hp.v480196

private lemma w236656 {g : R[X][X]} {δ : ℕ}
    (w731111 : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) : w628825 δ g (δ * g.natDegree) := by
  intro i hi
  have w660186 : i ≤ g.natDegree := le_natDegree_of_ne_zero hi
  have h := w731111 i
  have : ((δ * (g.natDegree - i) : ℕ) : ℤ) = δ * g.natDegree - δ * i := by
    push_cast [Nat.cast_sub w660186]
    ring
  have h' : ((g.coeff i).natDegree : ℤ) ≤ ((δ * (g.natDegree - i) : ℕ) : ℤ) := by exact_mod_cast h
  linarith

private lemma w628825.w463181 {g q : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (w198414 : w628825 δ g (δ * g.natDegree)) (hq : w628825 δ q E) (w419551 : q.natDegree ≤ g.natDegree) :
    w628825 δ (q %ₘ g) E := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) hb
  set c := q.coeff g.natDegree
  have w795580 : degree (q - C c * g) < degree g := by
    rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
    intro n hn
    have hn' : g.natDegree ≤ n := by exact_mod_cast hn
    rw [coeff_sub, coeff_C_mul]
    rcases hn'.eq_or_lt with h | h
    · subst h
      rw [hg.coeff_natDegree, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (w419551.trans_lt h), coeff_eq_zero_of_natDegree_lt h, mul_zero,
        sub_zero]
  have hr : q %ₘ g = q - C c * g := by
    have h1 : (q - C c * g) %ₘ g = q - C c * g := (modByMonic_eq_self_iff hg).2 w795580
    have h2 : (q - C c * g) %ₘ g = q %ₘ g := modByMonic_eq_of_dvd_sub hg ⟨-C c, by ring⟩
    rw [← h2, h1]
  rw [hr]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul, sub_zero]
    exact hq
  refine hq.v121055 ?_
  have := hq _ hc
  exact ((w188410 δ c c.natDegree fun _ => le_rfl).mul w198414).mono (by linarith)

private lemma w080474 {g : R[X][X]} (hg : g.Monic) {δ : ℕ}
    (w198414 : w628825 δ g (δ * g.natDegree)) (b : ℕ) : w628825 δ ((X : R[X][X]) ^ b %ₘ g) (δ * b) := by
  induction b with
  | zero =>
    exact w628825.w463181 hg w198414 (w405037 δ 0) (by simp)
  | succ b ih =>
    have hdvd : (X : R[X][X]) ^ (b + 1) %ₘ g = (X * (X ^ b %ₘ g)) %ₘ g := by
      refine modByMonic_eq_of_dvd_sub hg ⟨X * (X ^ b /ₘ g), ?_⟩
      linear_combination (-X) * modByMonic_add_div ((X : R[X][X]) ^ b) g
    rw [hdvd]
    have hN : (X * (X ^ b %ₘ g)).natDegree ≤ g.natDegree := by
      by_cases g1 : g = 1
      · simp [g1]
      have hlt := natDegree_modByMonic_lt ((X : R[X][X]) ^ b) hg g1
      have := natDegree_mul_le (p := (X : R[X][X])) (q := X ^ b %ₘ g)
      have := natDegree_X_le (R := R[X])
      omega
    exact w628825.w463181 hg w198414
      (((w578025 δ).mul ih).mono (by push_cast; ring_nf; rfl)) hN

private lemma w628825.v439107 {g p : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (w198414 : w628825 δ g (δ * g.natDegree)) (hp : w628825 δ p E) : w628825 δ (p %ₘ g) E := by
  have hsum : p %ₘ g = ∑ i ∈ p.support, C (p.coeff i) * ((X : R[X][X]) ^ i %ₘ g) := by
    change modByMonicHom g p = _
    conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
    rw [Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C_mul', map_smul, modByMonicHom_apply, ← C_mul']
  rw [hsum]
  refine w837816 _ _ _ fun i _ => ?_
  by_cases hc : p.coeff i = 0
  · rw [hc, C_0, zero_mul]
    exact w670816 δ E
  have := hp i hc
  exact ((w188410 δ _ _ fun _ => le_rfl).mul (w080474 hg w198414 i)).mono this

private lemma w551586 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) (s : ℕ)
    (w : n → ℤ) (hM : ∀ l k, M l k ≠ 0 → ((M l k).natDegree : ℤ) + w l ≤ s + w k) :
    w628825 s M.charpoly (s * Fintype.card n) := by
  have hentry : ∀ l k, w628825 s (Matrix.charmatrix M l k) (s + w k - w l) := by
    intro l k
    by_cases hlk : l = k
    · subst hlk
      rw [Matrix.charmatrix_apply_eq]
      refine ((w578025 s).mono (by simp)).v121055 (w188410 s _ _ fun h => ?_)
      have := hM l l h
      linarith
    · rw [Matrix.charmatrix_apply_ne _ _ _ hlk]
      refine (w188410 s _ _ fun h => ?_).v480196
      have := hM l k h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  refine w837816 _ _ _ fun σ _ => ?_
  refine ((w614561 _ _ _ fun i _ => hentry (σ i) i).mono (le_of_eq ?_)).v566596 _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ w]
  simp [Finset.card_univ, mul_comm]

theorem w382206 (g A : R[X][X]) (hg : g.Monic) (δ m : ℕ)
    (w731111 : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) (hA : A.natDegree ≤ m)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ m) (j : ℕ) :
    ((w458789 g A hg).coeff j).natDegree ≤ (m + δ * m) * (g.natDegree - j) := by
  have w198414 := w236656 w731111
  have w456188 : w628825 δ A (m + δ * m) := by
    intro i hi
    have h1 : i ≤ m := (le_natDegree_of_ne_zero hi).trans hA
    have h2 := hA' i
    have : (δ : ℤ) * i ≤ δ * m := by exact_mod_cast Nat.mul_le_mul_left δ h1
    have : ((A.coeff i).natDegree : ℤ) ≤ m := by exact_mod_cast h2
    linarith
  have hentry : ∀ l k : Fin (AdjoinRoot.powerBasis' hg).dim,
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) l k =
        ((A * X ^ (k : ℕ)) %ₘ g).coeff l := by
    intro l k
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul]
    exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ l).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  have hW := w551586
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)) (m + δ * m)
    (fun l => (δ : ℤ) * (l : ℕ)) fun l k h => by
      rw [hentry] at h ⊢
      have := w628825.v439107 hg w198414 (w456188.mul (w405037 δ k)) l h
      push_cast
      linarith
  rw [Fintype.card_fin] at hW
  replace hW : w628825 (m + δ * m) (w458789 g A hg) ((m + δ * m : ℕ) * g.natDegree) := hW
  by_cases hc : (w458789 g A hg).coeff j = 0
  · simp [hc]
  have key := hW j hc
  set wt := m + δ * m
  rcases le_total j g.natDegree with hj | hj
  · have : ((wt * (g.natDegree - j) : ℕ) : ℤ) = wt * g.natDegree - wt * j := by
      push_cast [Nat.cast_sub hj]
      ring
    have : (((w458789 g A hg).coeff j).natDegree : ℤ) ≤ ((wt * (g.natDegree - j) : ℕ) : ℤ) := by
      linarith
    exact_mod_cast this
  · rw [Nat.sub_eq_zero_of_le hj, mul_zero]
    have : (wt : ℤ) * g.natDegree ≤ wt * j := by exact_mod_cast Nat.mul_le_mul_left wt hj
    have : (((w458789 g A hg).coeff j).natDegree : ℤ) ≤ 0 := by linarith
    exact_mod_cast this

end w439130.w845435
