import P.M32726
set_option autoImplicit false

namespace w858682.Val
open Polynomial w740347.w307492
open MvPolynomial (optionEquivLeft totalDegree)
noncomputable section
variable {k L Γ τ : Type} [Field k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero Γ] (v w : Valuation L Γ) {g : ℕ} {y : τ → L}

theorem w951349 [IsAlgClosed L] {p : L[X]} (p0 : p ≠ 0) (h : ∀ i, w (p.coeff i) = v (p.coeff i)) {m : L} (m0 : m ≠ 0) (e : p.IsRoot m) :
    ∃ r, p.IsRoot r ∧ w r = v m := by_contra fun n => by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, v m = ρ := ⟨_, rfl⟩
  have w575353 : 0 < ρ := hρ ▸ v.pos_iff.2 m0
  obtain ⟨D, hD⟩ : ∃ D : L[X] → ℕ → Γ → Prop, ∀ p i M, D p i M ↔ w (p.coeff i) * ρ ^ i = M ∧ ∀ j ≠ i, w (p.coeff j) * ρ ^ j < M := ⟨_, fun _ _ _ => .rfl⟩
  have ad : ∀ p q i j M M', D p i M → D q j M' → M' < M → D (p + q) i M := fun p q i j M M' a b l => by
    rw [hD] at a b ⊢
    have s : ∀ n, w (q.coeff n) * ρ ^ n < M := fun n => (eq_or_ne n j).elim (fun e => e ▸ b.1.trans_lt l) fun e => (b.2 n e).trans l
    refine ⟨by rw [coeff_add, w.map_add_eq_of_lt_left (lt_of_mul_lt_mul_right' ((s i).trans_eq a.1.symm)), a.1], fun n e => ?_⟩
    exact (mul_le_mul_left ((congrArg w (coeff_add _ _ _)).trans_le (w.map_add _ _)) _).trans_lt (by rw [max_mul]; exact max_lt (a.2 n e) (s n))
  obtain ⟨i, M, M0, d⟩ := w734765 (P := fun p => ∃ i M, 0 < M ∧ D p i M) (Q := fun r => w r ≠ ρ)
    (fun a a0 => ⟨0, w a, w.pos_iff.2 a0, (hD _ _ _).2 ⟨by simp, fun j e => by simpa [coeff_C, e, w.pos_iff] using a0⟩⟩)
    (fun r p _ a ⟨i, M, M0, b⟩ => by
      rw [hD] at b
      have d1 : D (X * p) (i + 1) (ρ * M) := (hD _ _ _).2 ⟨by rw [coeff_X_mul, pow_succ', mul_left_comm, b.1], fun j e => by
        cases j with
        | zero => simpa using mul_pos w575353 M0
        | succ j => rw [coeff_X_mul, pow_succ', mul_left_comm]; exact mul_lt_mul_of_pos_left (b.2 j (by omega)) w575353⟩
      rcases eq_or_ne r 0 with rfl | z
      · exact ⟨_, _, mul_pos w575353 M0, by simpa using d1⟩
      have d2 : D (C (-r) * p) i (w r * M) := (hD _ _ _).2 (by
        simp only [coeff_C_mul, map_mul, w.map_neg, mul_assoc, b.1]
        exact ⟨trivial, fun j e => mul_lt_mul_of_pos_left (b.2 j e) (w.pos_iff.2 z)⟩)
      rw [sub_eq_add_neg, ← map_neg, add_mul]
      exact a.lt_or_gt.elim (fun l => ⟨_, _, mul_pos w575353 M0, ad _ _ _ _ _ _ d1 d2 (mul_lt_mul_of_pos_right l M0)⟩) fun l =>
        ⟨_, _, mul_pos (w.pos_iff.2 z) M0, add_comm (C (-r) * p) _ ▸ ad _ _ _ _ _ _ d2 d1 (mul_lt_mul_of_pos_right l M0)⟩)
    p p0 fun r a b => n ⟨r, a, b.trans hρ.symm⟩
  simp only [hD, h, ← hρ, ← map_pow, ← map_mul] at d
  have i0 : i ∈ p.support := mem_support_iff.2 fun z => M0.ne (by simpa [z] using d.1)
  rw [IsRoot, eval_eq_sum, sum_def, ← Finset.add_sum_erase _ _ i0, add_eq_zero_iff_neg_eq] at e
  exact (v.map_sum_lt M0.ne' fun j a => d.2 j (Finset.ne_of_mem_erase a)).ne ((congrArg v e).symm.trans ((v.map_neg _).trans d.1))
theorem w806244 {l : ℕ} {t : Fin l → ℕ} (i : Function.Injective t) (a b : Fin l → Γ) (a0 : ∀ j, a j ≠ 0) (w277002 : ∀ j, b j ≠ 0)
    (h : ∀ j, ∏ n, a n ^ t j ^ n.1 = ∏ n, b n ^ t j ^ n.1) (n : Fin l) : a n = b n := by
  obtain ⟨V, hV⟩ : ∃ V, V = Matrix.vandermonde fun j => (t j : ℤ) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin l → Additive Γˣ, ∀ j, d j = .ofMul (Units.mk0 _ (div_ne_zero (a0 j) (w277002 j))) := ⟨_, fun _ => rfl⟩
  have s : ∀ j, ∑ n, V j n • d n = 0 := fun j => Additive.toMul.injective (Units.ext (by
    simp only [hV, Matrix.vandermonde_apply, ← Nat.cast_pow, natCast_zsmul]
    simp [hd, toMul_sum, div_pow, h, Finset.prod_eq_zero_iff, w277002]))
  have : V.det • d n = ∑ j, V.adjugate n j • ∑ n, V j n • d n := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.one_apply]
  simp only [s, smul_zero, Finset.sum_const_zero] at this
  have := (smul_eq_zero.1 this).resolve_left (hV ▸ Matrix.det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp i))
  exact (div_eq_one_iff_eq (w277002 n)).1 (congrArg (fun u : Additive Γˣ => u.toMul.1) ((hd n).symm.trans this))
variable (k) in
def w691908 (g : ℕ) (y : τ → L) (a : L) : Prop :=
  ∃ P : MvPolynomial (Option τ) k, P ≠ 0 ∧ P.totalDegree ≤ g ∧ MvPolynomial.aeval (fun o => o.elim a y) P = 0
variable (y) in
def v657442 (P : MvPolynomial (Option τ) k) : L[X] := (optionEquivLeft k τ P).map (MvPolynomial.aeval y).toRingHom
theorem w992355 (P : MvPolynomial (Option τ) k) (x : L) : (v657442 y P).eval x = MvPolynomial.aeval (fun o => o.elim x y) P := by
  rw [v657442]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp only [map_add, Polynomial.map_add, eval_add, a, b]
  | mul_X p i a => simp only [map_mul, Polynomial.map_mul, eval_mul, a]; cases i <;> simp
theorem w669455 (P : MvPolynomial (Option τ) k) : (v657442 y P).natDegree ≤ P.totalDegree := natDegree_map_le.trans
  ((MvPolynomial.natDegree_optionEquivLeft _ _).trans_le (MvPolynomial.degreeOf_le_totalDegree _ _))
theorem w646982 (h : AlgebraicIndependent k y) {P : MvPolynomial (Option τ) k} (p : P ≠ 0) : v657442 y P ≠ 0 :=
  (Polynomial.map_ne_zero_iff h).2 ((optionEquivLeft k τ).map_ne_zero_iff.2 p)
theorem w691908.mono {g' : ℕ} {a : L} (h : w691908 k g y a) (l : g ≤ g') : w691908 k g' y a := h.imp fun _ h => ⟨h.1, h.2.1.trans l, h.2.2⟩
theorem w691908.w876644 {τ' : Type} {y' : τ' → L} {a : L} (h : w691908 k g y a) {f : τ → τ'} (i : Function.Injective f) (e : ∀ t, y' (f t) = y t) :
    w691908 k g y' a := h.elim fun P h => ⟨MvPolynomial.rename (Option.map f) P, (map_ne_zero_iff _ (MvPolynomial.rename_injective _
      (Option.map_injective i))).2 h.1, (MvPolynomial.totalDegree_rename_le _ _).trans h.2.1, by
    rw [MvPolynomial.aeval_rename, ← h.2.2]; congr 2; funext o; cases o <;> simp [e]⟩
theorem w691908.v185148 (p : MvPolynomial τ k) (l : p.totalDegree ≤ g) (o : 1 ≤ g) : w691908 k g y (MvPolynomial.aeval y p) :=
  ⟨.X none - MvPolynomial.rename some p, fun z => by
    simpa [MvPolynomial.bind₁_rename, Function.comp_def] using congrArg (MvPolynomial.aeval fun o => o.elim (p + 1) MvPolynomial.X) z,
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simpa using o) ((MvPolynomial.totalDegree_rename_le _ _).trans l)), by
      simp [MvPolynomial.aeval_rename, Function.comp_def]⟩
theorem w403806 [IsAlgClosed L] (h : AlgebraicIndependent k y) {m : L} (a : w691908 k g y m) : ∃ Q : MvPolynomial (Option τ) k, Q ≠ 0 ∧
    Q.totalDegree ≤ g ∧ (v657442 y Q).IsRoot m ∧ ∀ r, (v657442 y Q).IsRoot r → ∃ σ : L ≃ₐ[k] L, (∀ t, σ (y t) = y t) ∧ σ m = r := by
  obtain ⟨P, p0, p1, p2⟩ := a
  obtain ⟨Q, w087246, w105579, w358612⟩ : ∃ Q, Irreducible Q ∧ Q ∣ P ∧ MvPolynomial.aeval (fun o => o.elim m y) Q = 0 := by
    clear p1
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (p0 rfl).elim
    | unit u a => exact ((a.map _).ne_zero p2).elim
    | mul a i a0 b ih =>
      exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans p2)).elim (fun z => ⟨i, b, dvd_mul_right _ _, z⟩) fun z =>
        (ih a0 z).imp fun _ c => ⟨c.1, c.2.1.mul_left _, c.2.2⟩
  rw [← w992355] at w358612
  refine ⟨Q, w087246.ne_zero, (MvPolynomial.totalDegree_le_of_dvd_of_isDomain w105579 p0).trans p1, w358612, fun r e => ?_⟩
  let _ := (MvPolynomial.aeval y : MvPolynomial τ k →ₐ[k] L).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial τ k) L := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  let _ := FractionRing.liftAlgebra (MvPolynomial τ k) L
  have i := (MulEquiv.irreducible_iff (optionEquivLeft k τ)).2 w087246
  have i := ((i.isPrimitive ((natDegree_pos_iff_degree_pos.2 (degree_pos_of_root (w646982 h w087246.ne_zero) w358612)).trans_le
    natDegree_map_le).ne').irreducible_iff_irreducible_map_fraction_map (K := FractionRing (MvPolynomial τ k))).1 i
  have z : ∀ x, (v657442 y Q).IsRoot x → aeval x ((optionEquivLeft k τ Q).map (algebraMap _ (FractionRing (MvPolynomial τ k)))) = 0 :=
    fun x e => (aeval_map_algebraMap _ _ _).trans ((eval_map_algebraMap _ _).symm.trans e)
  obtain ⟨σ, s⟩ := conj ⟨_, i.ne_zero, z m w358612⟩ (b := r) (by rw [← minpoly.eq_of_irreducible i (z m w358612), map_mul, z r e, zero_mul])
  have f := (σ.restrictScalars (MvPolynomial τ k)).commutes
  exact ⟨.ofRingEquiv (f := σ.toRingEquiv) fun c => by simpa [RingHom.algebraMap_toAlgebra] using f (.C c),
    fun t => by simpa [RingHom.algebraMap_toAlgebra] using f (.X t), s⟩

variable (k L) in
def w123946 (al : ℕ → ℕ) : Prop := (∀ g, g ≤ al g) ∧ ∀ (τ κ : Type) [Fintype τ] [Fintype κ] g (y : τ → L) (u : κ → L) (P : MvPolynomial κ k),
  AlgebraicIndependent k y → Fintype.card τ + Fintype.card κ ≤ g → 1 ≤ g → (∀ l, w691908 k g y (u l)) → P.totalDegree ≤ g →
    w691908 k (al g) y (MvPolynomial.aeval u P)
def v551004 (g : ℕ) : ℕ := g ^ g * g + 1
def w570428 (al : ℕ → ℕ) (g : ℕ) : ℕ := al (g * v551004 g ^ g + g) + 1
def w074350 (al : ℕ → ℕ) (g : ℕ) : ℕ := v551004 g * w570428 al g * w570428 al g + 1
def w582664 (al : ℕ → ℕ) (g : ℕ) : ℕ := al (w570428 al g) + (g + (v551004 g * w570428 al g + w074350 al g * w074350 al g))

theorem w441847 [IsAlgClosed L] [Fintype τ] {al : ℕ → ℕ} (H : w123946 k L al) {x : L} (h : AlgebraicIndependent k fun o : Option τ => o.elim x y)
    (A : Finset L) (c : Fintype.card τ + 1 + A.card ≤ g) (a : ∀ b ∈ A, w691908 k g (fun o : Option τ => o.elim x y) b) :
    ∃ S A' : Finset L, 0 ∈ S ∧ S ⊆ A' ∧ Fintype.card τ + A'.card ≤ w582664 al g ∧ (∀ r ∈ A', w691908 k (w582664 al g) y r) ∧
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v w : Valuation L Γ), ∀ c ∈ S, (∀ r ∈ S, v (x - c) ≤ v (x - r)) →
        (∀ b ∈ A', w b = v b) → (∀ r ∈ S, w (x - r) = max (v (x - c)) (w (c - r))) →
          ∃ σ : L ≃ₐ[k] L, (σ x = x ∧ ∀ t, σ (y t) = y t) ∧ ∀ b ∈ A, w (σ b) = v b := by
  classical
  obtain ⟨l, B, w553964, w277002, w427540, Ab⟩ : ∃ (l : ℕ) (B : Fin l → L), l ≤ A.card ∧ (∀ i, B i ≠ 0) ∧ (∀ i, B i ∈ A) ∧ ∀ b ∈ A, b ≠ 0 → ∃ i, B i = b :=
    ⟨_, fun i => (A.erase 0).equivFin.symm i, Finset.card_erase_le, fun i => Finset.ne_of_mem_erase (Subtype.prop _), fun i =>
      Finset.mem_of_mem_erase (Subtype.prop _), fun b m z => ⟨(A.erase 0).equivFin ⟨b, Finset.mem_erase.2 ⟨z, m⟩⟩, by simp⟩⟩
  have hy : AlgebraicIndependent k y := h.comp some (Option.some_injective _)
  have g2 : g + 1 ≤ w570428 al g := Nat.succ_le_succ (le_add_self.trans (H.1 _))
  have w731638 : w570428 al g ≤ w582664 al g := (H.1 _).trans le_self_add
  choose P p0 p1 p2 using fun i => a _ (w427540 i)
  choose Q q0 w087246 w105579 w358612 using fun t : Fin (v551004 g) => w403806 h (H.2 _ _ (g * v551004 g ^ g + g) _ B (∏ i, .X i ^ t.1 ^ i.1) h (by simp; omega) (by omega)
    (fun i => (a _ (w427540 i)).mono le_add_self) ((MvPolynomial.totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ (v551004 g ^ g)
      fun i _ => by simpa using (Nat.pow_le_pow_left t.2.le _).trans (Nat.pow_le_pow_right t.pos (by omega))).trans
        (le_add_right (Nat.mul_le_mul_right _ (by simp; omega))))))
  simp only [map_prod, map_pow, MvPolynomial.aeval_X] at w105579 w358612
  obtain ⟨p, hp⟩ : ∃ p : Fin (v551004 g) × Fin (w570428 al g) → MvPolynomial (Option τ) k, ∀ s, p s = (optionEquivLeft k _ (Q s.1)).coeff s.2 :=
    ⟨_, fun _ => rfl⟩
  have pd : ∀ s, (p s).totalDegree ≤ w570428 al g := fun s => hp s ▸
    (MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans ((w087246 _).trans (Nat.le_succ _))
  obtain ⟨S, hS⟩ : ∃ S, S = insert 0 (Finset.univ.biUnion fun s => (v657442 y (p s)).roots.toFinset) := ⟨_, rfl⟩
  have s0 : (0 : L) ∈ S := hS ▸ Finset.mem_insert_self _ _
  have sc : S.card ≤ w074350 al g := hS ▸ (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_biUnion_le_card_mul _ _ _
    fun s _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((w669455 _).trans (pd s)))).trans_eq (by simp)))
  have w537118 : ∀ r ∈ S, w691908 k (w570428 al g) y r := fun r m => by
    simp only [hS, Finset.mem_insert, Finset.mem_biUnion, Multiset.mem_toFinset, mem_roots'] at m
    obtain rfl | ⟨s, -, m, e⟩ := m
    exacts [by simpa using w691908.v185148 (y := y) (0 : MvPolynomial τ k) (Nat.zero_le _) (by omega : 1 ≤ w570428 al g), ⟨p s, fun z => m (by simp [v657442, z]), pd s, (w992355 _ _).symm.trans e⟩]
  refine ⟨S, (Finset.univ.image fun s => (v657442 y (p s)).leadingCoeff) ∪ Finset.image₂ (· - ·) S S, s0, fun r m => Finset.mem_union_right _
    (Finset.mem_image₂.2 ⟨r, m, 0, s0, sub_zero r⟩), le_add_left (add_le_add (by omega) ((Finset.card_union_le _ _).trans (add_le_add
      (Finset.card_image_le.trans_eq (by simp)) ((Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul sc sc))))), fun r m => ?_,
    fun Γ _ v w c cS w962180 w412269 w648733 => ?_⟩
  · rcases Finset.mem_union.1 m with m | m
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 m
      exact (coeff_map _ _).symm.subst (motive := w691908 k _ y) (w691908.v185148 _
        ((MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans ((pd s).trans w731638)) (by omega))
    obtain ⟨r, m₁, s, m', rfl⟩ := Finset.mem_image₂.1 m
    simpa using (H.2 _ _ _ y ![r, s] (.X 0 - .X 1) hy (by simp; omega) (by omega) (Fin.forall_fin_two.2 ⟨w537118 r m₁, w537118 s m'⟩)
      ((MvPolynomial.totalDegree_sub _ _).trans (by simp; omega))).mono (g' := w582664 al g) le_self_add
  have co : ∀ t i, w ((v657442 (fun o : Option τ => o.elim x y) (Q t)).coeff i) = v ((v657442 (fun o : Option τ => o.elim x y) (Q t)).coeff i) :=
    fun t i => by
    rcases lt_or_ge i (w570428 al g) with u | u
    swap
    · simp [coeff_eq_zero_of_natDegree_lt (((w669455 _).trans (w087246 t)).trans_lt u)]
    rw [show (v657442 _ (Q t)).coeff i = _ from (coeff_map _ _).trans ((congrArg _ (hp (t, ⟨i, u⟩)).symm).trans (w992355 _ x).symm),
      (IsAlgClosed.splits _).eval_eq_prod_roots, map_mul, map_mul, w412269 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ _))), map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun r m => ?_))
    have m : r ∈ S := hS ▸ Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Multiset.mem_toFinset.2 m⟩)
    refine (w648733 r m).trans (le_antisymm ?_ ?_) <;> rw [w412269 _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem cS m))]
    exacts [max_le (w962180 r m) (by simpa using v.map_sub_le le_rfl (w962180 r m)), by simpa using v.map_add (x - c) (c - r)]
  choose σ s1 s2 using fun t => show ∃ σ : L ≃ₐ[k] L, (∀ o : Option τ, σ (o.elim x y) = o.elim x y) ∧
      w (σ (∏ i, B i ^ t.1 ^ i.1)) = v (∏ i, B i ^ t.1 ^ i.1) from
    (w951349 v w (w646982 h (q0 t)) (co t) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (w277002 i)) (w105579 t)).elim fun r e =>
      (w358612 t r e.1).imp fun _ s => ⟨s.1, (congrArg w (by simpa using s.2)).trans e.2⟩
  obtain ⟨s, -, u⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.univ) (f := fun t => σ t ∘ B) (n := l)
    (t := Fintype.piFinset fun i => (v657442 (fun o : Option τ => o.elim x y) (P i)).roots.toFinset) (fun t _ => Fintype.mem_piFinset.2 fun i =>
      Multiset.mem_toFinset.2 ((mem_roots (w646982 h (p0 i))).2 ((w992355 _ _).trans (by
        rw [← map_zero (σ t), ← p2 i, ← AlgEquiv.coe_algHom, MvPolynomial.comp_aeval_apply]
        congr 2; funext o; cases o <;> simp [s1])))) (by
      rw [Fintype.card_piFinset, Finset.card_fin]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul ((Finset.prod_le_pow_card _ _ g fun i _ => (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans ((w669455 _).trans (p1 i)))).trans (Nat.pow_le_pow_right (by omega) (by simp; omega))) (by omega)))
  obtain ⟨t₀, u0⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt u)
  refine ⟨σ t₀, ⟨s1 _ none, fun t => s1 _ (some t)⟩, fun b m => (eq_or_ne b 0).elim (fun z => by simp [z]) fun z => ?_⟩
  obtain ⟨i, rfl⟩ := Ab b m z
  refine w806244 (Fin.val_injective.comp (Finset.orderEmbOfCardLe _ u.le).injective) (fun i => w ((σ t₀ ∘ B) i)) (fun i => v (B i))
    (fun i => by simp [w277002]) (fun i => by simp [w277002]) (fun j => ?_) i
  rw [(Finset.mem_filter.1 u0).2.trans (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ u.le j)).2.symm]
  simpa using s2 (Finset.orderEmbOfCardLe _ u.le j)

end
end w858682.Val
