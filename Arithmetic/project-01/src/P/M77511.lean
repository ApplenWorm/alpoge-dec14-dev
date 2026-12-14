import P.M58825
import P.M68205
import P.M86796
import P.M57492
set_option autoImplicit false
noncomputable section
section
namespace w810138.w250134.w036596
open MvPolynomial
theorem w541142 {m C C' a e : ℕ} (he : e ≤ 64) (ha : a ≤ 2 * C + 5) (h : C' ≤ (512 * 64 ^ m * (e * C + 1)) ^ m) :
    a * C' * e + 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ (m + 1) := by
  have p : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 512 * 64 ^ m * (e * C + 1) ≤ 512 * 64 ^ (m + 1) * (C + 1) := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    nlinarith
  have h2 := h.trans (Nat.pow_le_pow_left h1 m)
  have h3 : 320 * (C + 1) + 1 ≤ 512 * 64 ^ (m + 1) * (C + 1) := by rw [pow_succ]; nlinarith
  have h4 : 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ (512 * 64 ^ (m + 1) * (C + 1))]
  generalize (512 * 64 ^ (m + 1) * (C + 1)) ^ m = V at h2 h4
  have h5 : a * C' * e ≤ 5 * (C + 1) * V * 64 := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left V h3]
theorem w248670 (h1 : w047994) (hS : w113473) (h0 : v019152) (h4 : w836303) : ∃ e : ℕ, e ≤ 64 ∧ ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → v071449 f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w005195 : Fin m → L)
      (ev : w377109 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → v827334 S' X Z T w005195 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), v827334 S (X ^ e) Z T ξ ev N' := by
  have p2 := w299695.w086616.v011996.add w299695.w086616.v011996
  have pr : w299695.w086616 _ fun X => w022064 (X + X) := ((((((w299695.w086616.const 2).mul p2).mul p2).add p2).add (w299695.w086616.const 1)).add
    (p2.mul ((p2.mul p2).add p2))).add p2
  obtain ⟨e, e₁, he⟩ := w299695.w086616.ex <| (pr.add (p2.mul p2)).add ((w299695.w086616.const 8).mul w299695.w086616.v011996)
  refine ⟨e, by rw [e₁]; decide, fun m F _ _ _ S f Y w085608 hf hS0 => ?_⟩
  clear e₁ pr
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
theorem w892633 (h1 : w047994) (hS : w113473) (h0 : v019152) (h4 : w836303) : ∀ m C : ℕ, ∃ C' : ℕ, C' ≤ (512 * 64 ^ m * (C + 1)) ^ m ∧
    ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
    2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
      (ev : w377109 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ v827334 S X (X ^ C) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := w248670 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, by simp, fun F _ _ _ S P w260135 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := w630204 h0 S (Z := P ^ C) w260135 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', b₁, ih⟩ := ih (e * C)
    have w919333 : w299695.w086616 C fun P => P ^ C := fun _ _ => le_rfl
    obtain ⟨a, e₁, ha⟩ := w299695.w086616.ex <| (((w919333.add (w299695.w086616.const 2)).mul w919333).add w919333).add w299695.w086616.v011996
    refine ⟨a * C' * e + 1, w541142 b₀ (by omega) b₁, fun F _ _ _ S P w260135 => ?_⟩
    clear e₁ b₁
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
theorem w910989 (h1 : w047994) (hS : w113473) (h0 : v019152) (h4 : w836303) : w088562 := fun m C R₀ hR hm₀ hC₀ =>
  let ⟨C', b, h⟩ := w892633 h1 hS h0 h4 m C
  ⟨C', b.trans (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hm₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hC₀)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), h⟩
end w810138.w250134.w036596
end

section
namespace w810138.w250134
open Polynomial
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}
theorem w950280 (p1 : w047994) (sh : w113473) (h3 : w478572) (w911673 : w009958) (w396678 : w088562) : w770768 := by
  intro m C R₀ hR hm₀ hC₀
  let w427552 : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let w953869 : ℕ → ℕ := fun X => 8 * (w427552 X * w427552 X)
  obtain ⟨c, b₀, hc⟩ : ∃ c, c ≤ R₀ ∧ ∀ W, 2 ≤ W → (fun X => 4 * (w953869 X * X) + 4 * (X * w427552 X) + 4 * w427552 X) W ≤ W ^ c := by
    have w351761 := w299695.w086616.v011996.mul w299695.w086616.v011996
    have w427540 : w299695.w086616 _ w427552 := (((((w351761.add (w299695.w086616.const 2)).mul w351761).add ((w299695.w086616.v011996.add (w299695.w086616.const 1)).mul w299695.w086616.v011996)).add w351761).add
      w299695.w086616.v011996).add (w299695.w086616.const 3)
    refine ⟨_, ?_, (((w299695.w086616.const 4).mul (((w299695.w086616.const 8).mul (w427540.mul w427540)).mul w299695.w086616.v011996)).add ((w299695.w086616.const 4).mul (w299695.w086616.v011996.mul w427540))).add
      ((w299695.w086616.const 4).mul w427540)⟩
    exact le_trans (by decide) hR
  obtain ⟨C', b₁, w396678⟩ := w396678 m (c * (C + 1)) _ (hR.E 1) (w299695.w718892 1 hm₀) (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 b₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hC₀)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))
  rw [w299695.w579519] at b₁
  refine ⟨C' * c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 4 b₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 4) b₁)
    refine w299695.up (w299695.v791119 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
  clear b₁
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, w517237, w390683, w763171, M⟩ := w396678 F S P hP
  have hc : 4 * (w953869 X * X) + 4 * (X * w427552 X) + 4 * w427552 X ≤ X ^ c := hc X (by omega)
  have w689860 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left w763171 c
  have hA : w427552 X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : w953869 X = 8 * (w427552 X * w427552 X) := rfl
  generalize w427552 X = A at *
  have := M.basis.isAlgebraic_field
  choose w413139 w601798 w659517 using M.poly
  have w714578 : ∀ i, ξ i ∈ w377109 T := fun i => w818435 M.pos (M.hs i).w564880
  have : FiniteDimensional (v436134 T) (IntermediateField.adjoin (v436134 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : v957260 T (N * ξ i₀) ≤ X := (w827130 (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (v436134 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, w855738, w603763⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have w603763 : ∀ k, w418758 (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (w603763 X _ (w538570 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((w488775.v224196 X).pow dg).2
  have w400965 : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) w855738
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.w362701, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), v767216])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval w413139 f) = w059768 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [w659517]; rfl
  have bN := w488775.v376620 M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, w137746⟩ : ∃ Q, w418758 Q (X ^ c) (2 ^ X ^ c) ∧ w059768 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have w114542 : ∀ n : ℤ, n.natAbs = N → w418758 (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (w418758.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval w413139 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((w114542 _ (by simp)).mul (w418758.v078602 _ fun k hk =>
        ((w603763 (k + 1)).comp (w538570 X) w601798).mul ((((w114542 _ (by simp)).mul (w418758.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((w488775.w504903 X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((w488775.w504903 X).mul ((w488775.v284890 (Finset.card_range X).le).mul (((w488775.w504903 _).mul ((w488775.w504903 X).pow le_rfl)).mul
        (w488775.w504903 _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (w059768 T) (N * ξ i₀) = 0 := by rw [← eval_map, w855738, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have w106151 := w603763 0
  generalize p.coeff 0 = G at w400965 w137746 w106151
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => w400965 (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ w106151 : w418758 (MvPolynomial.C g) _ _).mono le_rfl ((w488775.w504903 _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) w137746
      rw [hg, v939105 ev (w714578 _) (w713358 _ w714578 Q), w921950 ev w714578] at this
      simpa [M.w362701] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, w095620, he, w087246, w105579, w358612⟩ := sh _ G w400965
  have w327731 := (p1 _ _ _ _ w106151).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have w352859 : ∀ j, w418758 (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), w418758 (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((w418758.C _).mul (w418758.X k)).mono (by omega) (by simpa using (w488775.v284890 ((he i).2.trans (Nat.succ_le_succ w327731))).2)
    exact Fin.cases (w106151.mono (by omega) ((w488775.w504903 _).le (by omega))) fun j =>
      ((this _ _).v121055 (this _ _)).mono le_rfl (((w488775.w504903 _).add (w488775.w504903 _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => w059768 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have w951878 := w859817 e G b (T 0 / e 0)
  simp only [← eT] at w951878
  change _ = T' 0 at w951878
  obtain ⟨N', n0, n1, w570428⟩ := v791119 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using w357067.v665726 (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (w357067.v910903 (T := T') j.succ).mono (by omega) (w538570 A))
    (fun i => (he i).2.trans (by omega)) w095620 (Nat.pos_of_ne_zero d0) (by omega) w087246 w105579 (fun k => (w358612 _ _ w106151 k).mono
      (by omega) (by
        have := (((w488775.v284890 (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (w488775.w504903 ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((w357067.v910903 0).mono (by omega) (w538570 A)) w951878
  simp only [← eT, ← hB] at n1 w570428
  have w878625 : ∀ i, T i ∈ w377109 T' := fun i => w818435 n0 (w570428 i).w564880
  have eA : w377109 T' = w377109 T := le_antisymm
    (fun a ha => w160371.2 fun O h1 h2 => w160371.1 ha O (fun j => w713358 O h1 _) h2)
    fun a ha => w160371.2 fun O h1 h2 => w160371.1 ha O (fun j => w160371.1 (w878625 j) O h1 h2) h2
  have bs := w340776 M.basis w878625
  obtain ⟨w521630, w000881⟩ : ∃ w521630 : w377109 T' →+* F, ∀ a, val w521630 a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have w456038 : v436134 T' ≤ v436134 T := w063855 fun j => w713358 _ (w176578 T) _
  have w475049 : v436134 T ≤ v436134 ξ := w063855 fun j => w659517 j ▸ w713358 _ (w176578 ξ) _
  have w892533 : ∀ i, b i ∈ v436134 T' := Fin.cases (zero_mem _) fun j => div_mem (w176578 T' _) (natCast_mem _ _)
  have bN' := w488775.v376620 n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, w521630, N' ^ X * N, w517237, by omega, w689860, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (w000881 _).trans (M.w362701 i), fun j => ⟨_, ((w352859 j).comp (w538570 X) w601798).mono (by omega)
      (((w488775.w504903 A).mul ((w488775.w504903 X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, w137746⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (v563462 n0 (w538570 _) w570428 ((w911673 _ L T M.basis _ X _ (w538570 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((w488775.w504903 X).mul ((w488775.w504903 _).pow le_rfl))).le (by omega))
  · have r1 := w768924 w456038 (div_mem (w176578 T 0) (natCast_mem _ (e 0))) w892533 eT (p := map (w059768 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, w105579, coeff_C_of_ne_zero d0] at this
        simp [w095620] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (w713358 _ w892533 _) (by split_ifs; exacts [w176578 T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans w951878).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [w545415 w475049] at r2
    rw [w545415 (w456038.trans w475049), ← IntermediateField.relfinrank_mul_relfinrank w456038 w475049, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (w087246.trans_le w327731)))).trans (by omega)
  · have w617143 : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at w617143
    have := M.indep _ ((sf.comp (w538570 A) w352859).mono (by omega) (((w488775.w504903 _).mul ((w488775.w504903 A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [w000881]
      simp only [T', w576856, w921950 ev (w113124 T)])
    refine w297603 bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
end w810138.w250134
end
