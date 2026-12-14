module
public import P.M57040
public import P.M63213
public import P.M86776
public import P.M69166
public import P.M74848
public import P.M78028

@[expose] public section

noncomputable section

namespace w439130.w611278.v281166

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem w498412 (g : ℕ) : Fintype.card (w574215 g) = w957111 g := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm, w957111]

private theorem w025949 {d : ℕ} {F : w034115 g} (hF : w912376 d F) (e : ℕ) :
    w912376 (d * e) (F ^ e) := by
  induction e with
  | zero => simpa using w817499 (g := g) 1
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hF

private theorem w599207 {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → w034115 g)
    (hF : ∀ i ∈ s, w912376 (d i) (F i)) : w912376 (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w817499 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem w171641 (hM : 0 < M) {ι : Type} [Fintype ι] (Y : ι → w034115 g) (w e : ι → ℕ)
    {H E W : ℕ} (hH : 1 ≤ H) (w819663 : ∀ i, w401280 M (w i) H E (Y i)) (hwe : ∑ i, w i * e i = W)
    (hde : ∑ i, e i ≤ W) :
    w401280 M W (2 ^ (w957111 g * Fintype.card ι) * (2 ^ w957111 g * H) ^ W)
      ((E + w957111 g) * W + w957111 g * Fintype.card ι) (∏ i, Y i ^ e i) := by
  have h := w668095 hM Finset.univ (fun i => w i * e i)
    (fun i => (2 ^ Fintype.card (w574215 g) * H) ^ e i) (fun i => (E + Fintype.card (w574215 g)) * e i)
    (fun i => Y i ^ e i) fun i _ => (w819663 i).pow hM (e i)
  rw [hwe, w498412] at h
  refine h.mono ?_ ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hde)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card ι)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hde) _

private theorem w348824 (hM : 0 < M) :
    haveI : NeZero (8 * M ^ 2) := ⟨by positivity⟩
    Fintype.card (w985452 g M) = w948146 g M := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  simp only [w985452, w935068, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, w948146]
  ring_nf

theorem w029774 (hM : 0 < M) {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → w034115 g)
    (Y : w985452 g M → ι → w034115 g) (w : ι → ℕ) {k H E C : ℕ} (i₀ : ι)
    (hcard : w957111 g + 2 ≤ Fintype.card ι) (hi₀ : w i₀ = 1) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hX : ∀ i, X i ∈ w666587 g M ∧ w912376 (w i) (X i))
    (hY : ∀ (Γ : w398124 g M) (i : ι), Γ.v576004 (Y Γ.w925134 i) = X i)
    (w819663 : ∀ κ i, w401280 M (w i) H E (Y κ i)) (w307406 : w764859 g M C) :
    ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ P.totalDegree ≤ w196472 g M (Fintype.card ι) k C ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ w709602 g M (Fintype.card ι) k H E C ∧ aeval X P = 0 := by
  classical
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = w394733 g M r k C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = w196472 g M r k C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C * (W + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = w901838 g M r k H E C := ⟨_, rfl⟩
  rw [← hr, ← hW]
  have hk : 1 ≤ k := hi₀ ▸ (hw i₀).2
  have hr1 : 1 ≤ r := by omega
  have hS' : S = 2 * (w948146 g M * (8 * M ^ 2)) * (3 * C * k * r) ^ w957111 g := by
    rw [hS, w394733]
    ring
  have w036682 : 0 < w948146 g M := by
    unfold w948146
    have := Nat.factorial_pos (M ^ (2 * g))
    positivity
  have w871604 : 1 ≤ S := by
    rw [hS']
    have : 0 < 3 * C * k * r := by positivity
    have := pow_pos this (w957111 g)
    have : 0 < 8 * M ^ 2 := by positivity
    nlinarith [Nat.mul_le_mul w036682 this]
  have w328628 : W = r * k * (S - 1) := by rw [hW, hS, w196472]
  have hsub : Fintype.card {j // j ≠ i₀} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]
  have hsum : ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ W := by
    calc ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ ∑ _j : {j // j ≠ i₀}, k * (S - 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hw j).2
      _ = (r - 1) * (k * (S - 1)) := by rw [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
      _ ≤ W := by rw [w328628, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set e := w092120 w i₀ W (S - 1)
  have hwe : ∀ a, ∑ i, w i * e a i = W := fun a => w494650 hi₀ hsum a
  have hde : ∀ a, ∑ i, e a i ≤ W := fun a => w334491 (fun i => (hw i).1) hi₀ hsum a
  have w295639 : ∀ κ a, w401280 M W (2 ^ (w957111 g * r) * (2 ^ w957111 g * H) ^ W)
      ((E + w957111 g) * W + w957111 g * r) (∏ i, Y κ i ^ e a i) := fun κ a => by
    rw [hr]
    exact w171641 hM (Y κ) w (fun i => e a i) hH (w819663 κ) (hwe a) (hde a)
  choose wt hwt using fun κ a m => (w295639 κ a).2.2 m
  let dec : (w574215 g → Fin (2 * T + 1)) → w574215 g → ℤ := fun i p => (i p : ℤ) - T
  let Mat : Matrix (w985452 g M × (w574215 g → Fin (2 * T + 1)) × Fin (8 * M ^ 2))
      ({j // j ≠ i₀} → Fin (S - 1 + 1)) ℤ := fun x a =>
    if w474517 (dec x.2.1) ≤ (T : ℤ) then wt x.1 a (dec x.2.1) x.2.2 else 0
  have w347918 : ∀ x a, |Mat x a| ≤ (A : ℤ) := by
    rintro ⟨κ, i, j⟩ a
    simp only [Mat]
    split_ifs with w592256
    · obtain ⟨-, hb⟩ := hwt κ a (dec i)
      have w147913 : (w474517 (dec i)).toNat + 1 ≤ T + 1 := by omega
      calc |wt κ a (dec i) j| ≤ ∑ j', |wt κ a (dec i) j'| :=
            Finset.single_le_sum (f := fun j' => |wt κ a (dec i) j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ _ := hb
        _ ≤ (A : ℤ) := by
          rw [hA, w901838, ← hW, ← hT]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w147913 _)
    · simp
  have hcol : Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) = S ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub, Nat.sub_add_cancel w871604]
  have hrows : 2 * Fintype.card (w985452 g M × (w574215 g → Fin (2 * T + 1)) × Fin (8 * M ^ 2)) ≤
      Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) := by
    rw [hcol, Fintype.card_prod (w985452 g M), w348824 hM, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, w498412, hT, w328628, hS']
    have h := w567733 (w957111 g) r k C (w948146 g M * (8 * M ^ 2)) (by omega) hk hC
    calc _ = 2 * (w948146 g M * (8 * M ^ 2) * (2 * (C * (r * k * (2 * (w948146 g M * (8 * M ^ 2)) *
          (3 * C * k * r) ^ w957111 g - 1) + 1)) + 1) ^ w957111 g) := by ring
      _ ≤ _ := h
  obtain ⟨c, hc0, hcM, hcb⟩ := w439130.w056416.w959073 Mat A w347918 hrows Fintype.card_pos
  rw [hcol] at hcb
  let P : MvPolynomial ι ℤ := ∑ a, monomial (e a) (c a)
  have w775877 : Function.Injective e := w275677 w i₀ W (S - 1)
  have hcoeff : ∀ b, P.coeff (e b) = c b := fun b => by
    simp only [P, coeff_sum, coeff_monomial, w775877.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsupp : P.support ⊆ Finset.univ.image e := fun b hb => by
    rw [mem_support_iff] at hb
    by_contra hn
    refine hb ?_
    simp only [P, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun a _ =>
      ite_eq_right_iff.2 fun h => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩) hn
  have w835976 : aeval X P = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
    simp only [P, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast]
  refine ⟨P, fun hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hc0
    exact hb (by rw [← hcoeff b, hP]; simp)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hde a
  · calc ∑ b ∈ P.support, (P.coeff b).natAbs ≤ ∑ b ∈ Finset.univ.image e, (P.coeff b).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = ∑ a, (c a).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => w775877 h]
          simp only [hcoeff]
      _ ≤ ∑ _a : {j // j ≠ i₀} → Fin (S - 1 + 1), S ^ (r - 1) * (A + 1) := Finset.sum_le_sum fun a _ => by
          have h := hcb a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ = w709602 g M r k H E C := by
          rw [Finset.sum_const, Finset.card_univ, hcol, smul_eq_mul, w709602, ← hS, ← hA, mul_assoc]
  ·
    have w956671 : ∀ a, ∏ i, X i ^ e a i ∈ w666587 g M ∧ w912376 W (∏ i, X i ^ e a i) := fun a => by
      refine ⟨Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hX i).1 _, ?_⟩
      have h := w599207 Finset.univ (fun i => w i * e a i) (fun i => X i ^ e a i)
        fun i _ => w025949 (hX i).2 (e a i)
      rwa [hwe a] at h
    rw [w835976]
    refine w307406 W _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (w956671 a)))
      fun Γ G _ hG m hm => ?_
    have w275348 : Γ.v576004 (∑ a, (c a : ℂ) • ∏ i, Y Γ.w925134 i ^ e a i) = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
      simp only [map_sum, map_smul, map_prod, map_pow, hY]
    rw [Γ.w811714 (hG.trans w275348.symm), map_sum]
    simp only [map_smul, smul_eq_mul]
    by_cases hadm : w249429 m
    · have w459353 : w474517 m ≤ (T : ℤ) := by rw [hT]; push_cast; exact hm
      have w046396 : ∀ p, |m p| ≤ (T : ℤ) := w055022 hadm w459353
      let i : w574215 g → Fin (2 * T + 1) := fun p =>
        ⟨(m p + T).toNat, by have := abs_le.1 (w046396 p); omega⟩
      have w554030 : dec i = m := funext fun p => by
        have := abs_le.1 (w046396 p)
        simp only [dec, i]
        omega
      have w908846 : ∀ j, ∑ a, wt Γ.w925134 a m j * c a = 0 := fun j => by
        have h := congrFun hcM (Γ.w925134, i, j)
        simp only [mulVec, dotProduct, Mat, w554030, w459353, ite_true, Pi.zero_apply] at h
        exact h
      simp only [fun a => (hwt Γ.w925134 a m).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℂ) * w794249 M ^ (j : ℕ)) (w908846 j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [(w295639 Γ.w925134 a).1.w601093 hM W hadm, mul_zero]

end w439130.w611278.v281166
