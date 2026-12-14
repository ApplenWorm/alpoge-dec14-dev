import P.M01545
set_option autoImplicit false
noncomputable section
namespace w810138.w250134.w036596
open MvPolynomial

theorem w381272 (h1 : w047994) (hS : w113473) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {Y : ℕ} (w085608 : f ≠ 0) (hf : v071449 f Y) :
    ∃ (c : τ → ℕ) (N : ℤ) (Q : Polynomial (MvPolynomial τ ℤ)), N ≠ 0 ∧ (∀ i, 0 < c i ∧ c i ≤ 2 ^ Y) ∧
      Q.natDegree = f.totalDegree ∧ f.totalDegree ≤ Y ∧ Q.coeff f.totalDegree = C N ∧
      (∀ k, v071449 (Q.coeff k) ((Y + 2) * Y + Y)) ∧ ∀ (L : Type) [Field L] (w : τ → L) (t : L),
        (Q.map (w059768 w)).eval t = aeval (fun i => w i + c i * t) f := by
  obtain ⟨c, N, w314287, hc, a, b, d⟩ := hS τ f w085608
  have hd := (h1 τ f _ _ hf).1
  refine ⟨c, N, _, w314287, fun i => ⟨(hc i).1, ((hc i).2.trans (Nat.succ_le_succ hd)).trans Nat.lt_two_pow_self⟩, a, hd, b,
    fun k => (d _ _ hf k).mono (Nat.le_add_left _ _) ?_, fun L _ w t => w573959 w c t f⟩
  have : (Y : ℝ) + 2 ≤ 2 ^ (Y + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := Y + 2)).le
  rw [pow_add _ _ Y, pow_mul]
  gcongr

theorem w166873 {L τ : Type} [Field L] [CharZero L] {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d : ℕ} (w : τ → L)
    {s : L} (hd : q.natDegree = d) (lc : q.coeff d = C N) (w314287 : N ≠ 0) (s0 : (Polynomial.C s).coeff d = 0) :
    ∃ p : Polynomial L, p.Monic ∧ p.natDegree = d ∧
      (∀ k, p.coeff k = (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L)) ∧
      ∀ t, p.eval t = 0 ↔ (q.map (w059768 w)).eval t = s := by
  have n0 : (N : L) ≠ 0 := Int.cast_ne_zero.2 w314287
  have co : ∀ k, ((q.map (w059768 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).coeff k =
      (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L) := fun k => by
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_map, w576856, Rat.cast_inv, Rat.cast_intCast]
  have le : ((q.map (w059768 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le
  have c1 := co d
  rw [s0, lc] at c1
  replace c1 := c1.trans (show _ = (1 : L) by simp [n0])
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d le c1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero), co, fun t => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (inv_ne_zero n0)

theorem w993107 {σ L F : Type} [Field L] [CharZero L] [Field F] [CharZero F] {T : σ → L} (φ : w377109 T →+* F) (q : ℚ) :
    val φ (q : L) = q := by
  have d0 : (q.den : F) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q : L) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have := v939105 φ (w058158 T q) (natCast_mem _ q.den)
  rw [e, v245946, v009364] at this
  rw [Rat.cast_def (K := F), this]; field_simp

theorem w444260 (R : Type) [Field R] (m : ℕ) : ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : IsAlgClosed L)
    (T : Fin m → L), IsTranscendenceBasis R T := by
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin m) R)) (nonZeroDivisors (MvPolynomial (Fin m) R))
  exact ⟨_, _, _, inferInstance, _, ((IsTranscendenceBasis.mvPolynomial (Fin m) R).algebraMap_comp
    (A := FractionRing (MvPolynomial (Fin m) R))).algebraMap_comp
    (A := AlgebraicClosure (FractionRing (MvPolynomial (Fin m) R)))⟩

theorem w630204 (h0 : v019152) {m : ℕ} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) {X Z : ℕ}
    (hX : 2 ≤ X) (h : Indep S Z) : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L)
      (ev : w377109 T →+* F), v827334 S X Z T T ev 1 := by
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := w444260 ℚ m
    exact ⟨L, _, algebraRat.charZero L, i, T, by convert h; exact Subsingleton.elim _ _⟩
  obtain ⟨ev, w000881⟩ := (h0 _ L T hT F).1 S
  refine ⟨L, _, _, inferInstance, T, ev, hT, one_pos, Nat.one_le_two_pow, fun i => ?_, w000881,
    fun j => ⟨MvPolynomial.X j, w172116 (w913296 j) (by omega), by simp⟩, (w768924 _ ?_).2, by simpa only [w000881] using h⟩
  · simpa using (w357067.v910903 (T := T) i).mono (by omega : 1 ≤ X) (w755410 X)
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp; omega, fun x hx => ⟨fun _ => x, fun _ => ?_, by simp⟩⟩
    rw [w211486]
    exact w102670 (E := (v436134 T).toSubfield) (fun a => a.2) (Set.range_subset_iff.2 (w176578 T)) hx

theorem w628414 {f : ℕ → ℕ} (h : w497977 f) : w497977 fun X => w022064 (f X) :=
  ((((((w497977.const 2).mul h).mul h).add h).add (w497977.const 1)).add (h.mul ((h.mul h).add h))).add h

theorem w690917 {ν n Y : ℕ} (h : ν ≤ 2 ^ Y) (h' : n ≤ 2 ^ Y) : ν ^ Y * n ≤ 2 ^ (Y * Y + Y) := by
  rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left h Y) h'
theorem w954770 {a b Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : b ≤ 2 ^ Y') : a * b ≤ 2 ^ (Y + Y') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
theorem w579304 {a Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : Y ≤ Y') : a ≤ 2 ^ Y' := h.trans (Nat.pow_le_pow_right two_pos h')

theorem v791119 (h1 : w047994) (hS : w113473) (h0 : v019152) (h4 : w836303) : ∃ e : ℕ, ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → v071449 f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w005195 : Fin m → L)
      (ev : w377109 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → v827334 S' X Z T w005195 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), v827334 S (X ^ e) Z T ξ ev N' := by
  have p2 := w497977.v011996.add w497977.v011996
  obtain ⟨e, he⟩ := ((w628414 p2).add (p2.mul p2)).add ((w497977.const 8).mul w497977.v011996)
  refine ⟨e, fun m F _ _ _ S f Y w085608 hf hS0 => ?_⟩
  obtain ⟨c, N₁, Q, w314287, hc, nd, w492105, lc, hQ, w169460⟩ := w381272 h1 hS w085608 hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T w005195 ev N X Z w468464 w130497 M => ?_⟩
  have he : w022064 (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X w468464
  refine ⟨by omega, ?_⟩
  have w766565 : ∀ i, c i ≤ 2 ^ X := fun i => w579304 (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have w090228 : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, w579066, w247127⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = w005195 j :=
    ⟨Fin.cons 0 fun j => w005195 j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have w095620 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := w954770 M.le (w766565 0)
  have hw : ∀ i, w134706 T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [w579066, mul_zero]; exact w120593) fun j => by
    rw [Nat.cast_mul, mul_assoc, w247127]; exact w663026 (M.hs j) (Nat.le_add_right _ _)
  have w619114 : ∀ i, w i ∈ w377109 T := fun i => w090558 w095620 (hw i).w564880
  have w285451 : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [w579066, v767216]; field_simp; simp) fun j => by
    have := M.w362701 j
    rw [← w247127, v939105 ev (natCast_mem _ _) (w619114 _), v009364] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, w855738⟩ := w166873 w (s := 0) nd lc w314287 (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, w150603, ht, w326395⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (w713358 _ w619114 _) (w058158 T _)) (by
      have a := w169460 F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [w285451] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, v939105 ev (w713358 _ w619114 _) (w058158 T _), w921950 ev w619114, w993107, Polynomial.coeff_map, w576856]
      ring)
  have hQ' : ∀ k, v071449 (Q.coeff k) (X + X) := fun k => w172116 (hQ k) (by omega)
  have hr := w938261 h1 h4 M.basis nd (by omega) lc w314287 hQ' w095620 hν hw w120593 (by simp) ((w855738 t).1 ht)
  have hA := w690917 hν (w961414 (lc ▸ hQ' _))
  have w160042 : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos w095620 _) (Int.natAbs_pos.2 w314287)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA w160042
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos w095620 w160042, w579304 (w954770 hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (w768924 _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact w663026 (w058717 (Y := w022064 (X + X) + (X + X) * (X + X) + 4 * X) (w663026 (w713040 (w411683 hA) (hw i)) (by omega))
      (w663026 (w713040 (w411683 (w954770 hν (w766565 i))) hr) (by omega))) (by omega)
  · rw [v854966 ev (w619114 i) (mul_mem (natCast_mem _ _) w150603), v939105 ev (natCast_mem _ _) w150603, v009364, w326395, w285451]
  · obtain ⟨G, hG, w659517⟩ := M.poly j
    have w838305 : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, w172116 (w702801 hG fun i => w084998 (w766565 0) (w766565 i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← w659517]
    congr 2
    funext i
    simp [w579066, ← w247127]
    ring
  · have al : Algebra.IsAlgebraic (v436134 T) L := M.basis.isAlgebraic_field
    have := w115248 (K := v436134 T) w005195
    have w278660 : ∀ i, w i ∈ IntermediateField.adjoin (v436134 T) (Set.range w005195) :=
      Fin.cases (w579066 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (w247127 j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := w947049 (K := IntermediateField.adjoin (v436134 T) (Set.range w005195)) pm.ne_zero (fun k => by
      rw [w211486, pc]; exact mul_mem (w713358 _ w278660 _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [w211486] at r1
    refine ((w389093 _).trans r1).mono subset_rfl (w102670 (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (v436134 T) (Set.range w005195))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, w278660 i⟩ : IntermediateField.adjoin (v436134 T) (Set.range w005195)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))

theorem w396678 (h1 : w047994) (hS : w113473) (h0 : v019152) (h4 : w836303) : w725296 := by
  obtain ⟨e, st⟩ := v791119 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, fun F _ _ _ S P w260135 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := w630204 h0 S (Z := P ^ C) w260135 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', ih⟩ := ih (e * C)
    have w919333 : w497977 fun P => P ^ C := ⟨C, fun _ _ => le_rfl⟩
    obtain ⟨a, ha⟩ := (((w919333.add (w497977.const 2)).mul w919333).add w919333).add w497977.v011996
    refine ⟨a * C' * e + 1, fun F _ _ _ S P w260135 => ?_⟩
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := w630204 h0 S w260135 h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, w085608⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ w085608 hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P w260135
    obtain ⟨r, X, L, _, _, _, T, w005195, ev, N, w517237, w390683, w763171, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨w198598, ξ, N', M'⟩ := st _ L T w005195 ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left w763171 e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
end w810138.w250134.w036596
