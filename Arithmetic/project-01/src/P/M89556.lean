module
public import P.M84983
public import P.M49920
public import P.M73496
public import P.M89499

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w764083
open Polynomial w439130.V.w618655
open w439130.w290523.w451509.v686540 (w661807 w775919 w480501)

variable {σ : Type}

def v686540 (d b : ℕ) (F : (MvPolynomial σ ℤ)[X]) : Prop := F.natDegree ≤ d ∧ ∀ k, v992012 b (F.coeff k)

theorem w175792 {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 b P) (hb : b ≤ b') : v992012 b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hb)⟩

theorem w285555 (b : ℕ) : v992012 b (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem w555961 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 b P) (hQ : v992012 b Q) :
    v992012 (b + 1) (P + Q) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ _)) (hQ.1.trans (Nat.le_succ _))),
    ?_⟩
  have h := w480501 P Q
  have hP2 : w661807 P ≤ 2 ^ b := hP.2
  have w376242 : w661807 Q ≤ 2 ^ b := hQ.2
  show w661807 (P + Q) ≤ 2 ^ (b + 1)
  rw [pow_succ]
  omega

theorem w780998 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 b P) : v992012 b (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

theorem w001962 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 b P) (hQ : v992012 b Q) :
    v992012 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact w555961 hP (w780998 hQ)

theorem w558296 {b b' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 b P) (hQ : v992012 b' Q) :
    v992012 (b + b') (P * Q) :=
  w439130.w290523.w451509.v686540.w712283.w248387 w775919 hP hQ

theorem w883984 {ι : Type} (s : Finset ι) {b : ℕ} (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, v992012 b (f i)) :
    v992012 (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w285555 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := w175792 (hf a (Finset.mem_insert_self a s)) (Nat.le_add_right b s.card)
    exact w555961 h2 h1

theorem w587752 {d d' b b' : ℕ} {F : (MvPolynomial σ ℤ)[X]} (h : v686540 d b F) (hd : d ≤ d') (hb : b ≤ b') :
    v686540 d' b' F := ⟨h.1.trans hd, fun k => w175792 (h.2 k) hb⟩

theorem w467643 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 b P) : v686540 0 b (C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hP
  · exact w285555 b

theorem w516445 (b : ℕ) : v686540 1 b (X : (MvPolynomial σ ℤ)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs
  · exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  · exact w285555 b

theorem w492586 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : v686540 d b F) (hG : v686540 d b G) :
    v686540 d (b + 1) (F + G) :=
  ⟨(natDegree_add_le F G).trans (max_le hF.1 hG.1), fun k => by rw [coeff_add]; exact w555961 (hF.2 k) (hG.2 k)⟩

theorem w714775 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : v686540 d b F) : v686540 d b (-F) :=
  ⟨by rw [natDegree_neg]; exact hF.1, fun k => by rw [coeff_neg]; exact w780998 (hF.2 k)⟩

theorem w118717 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : v686540 d b F) (hG : v686540 d b G) :
    v686540 d (b + 1) (F - G) := by
  rw [sub_eq_add_neg]
  exact w492586 hF (w714775 hG)

theorem w067796 {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial σ ℤ)[X])
    (hf : ∀ i ∈ s, v686540 d b (f i)) : v686540 d (b + s.card) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact w883984 s _ fun i hi => (hf i hi).2 k

theorem w779533 {d d' b b' : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : v686540 d b F) (hG : v686540 d' b' G) :
    v686540 (d + d') (b + b' + (d + 1)) (F * G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hF.1 hG.1), fun k => ?_⟩
  rw [coeff_mul]
  have h : v992012 (b + b' + ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card)
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2) :=
    w883984 _ _ fun x _ => w558296 (hF.2 _) (hG.2 _)
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F.coeff x.1 * G.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (not_le.mp hx)), zero_mul]
  rw [hsum]
  refine w175792 h (Nat.add_le_add_left ?_ _)
  calc ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card
      ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp [Nat.lt_succ_of_le hx.2]
        · simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
          ext
          · exact hxy
          · omega
    _ = d + 1 := Finset.card_range _

theorem w108425 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : v686540 d b F) (k : ℕ) :
    v686540 (k * d) (k * (b + (k + 1) * (d + 1))) (F ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact w439130.w290523.w451509.v686540.w712283.w002415
    · exact w285555 0
  | succ k ih =>
    rw [pow_succ]
    refine w587752 (w779533 ih hF) (by ring_nf; omega) ?_
    nlinarith

theorem w587112 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : v686540 d b F) :
    v686540 d (b + d) (derivative F) := by
  refine ⟨(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.1), fun k => ?_⟩
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · have h := hF.2 (k + 1)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [show ((k : MvPolynomial σ ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        MvPolynomial.totalDegree_C]
      have := h.1
      omega
    · rw [show F.coeff (k + 1) * ((k : MvPolynomial σ ℤ) + 1) = ((k : ℤ) + 1) • F.coeff (k + 1) by
        rw [zsmul_eq_mul]; push_cast; ring]
      have h2 : w661807 (F.coeff (k + 1)) ≤ 2 ^ b := h.2
      show w661807 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ 2 ^ (b + d)
      have hs : w661807 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ (k + 1) * w661807 (F.coeff (k + 1)) := by
        unfold w661807
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => ?_)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have w053627 : k + 1 ≤ 2 ^ d := hk.trans (Nat.lt_two_pow_self).le
      calc _ ≤ (k + 1) * w661807 (F.coeff (k + 1)) := hs
        _ ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul w053627 h2
        _ = 2 ^ (b + d) := by rw [pow_add, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (by omega)), zero_mul]
    exact w285555 _

theorem w405528 {g d D b : ℕ} {W F : (MvPolynomial σ ℤ)[X]} (hW : W.Monic) (hWs : v686540 d g W)
    (hF : v686540 D b F) : v686540 d (b + (g + 1) * D + (D + 2)) (F %ₘ W) := by
  classical
  have hsplit : F %ₘ W = ∑ k ∈ Finset.range (D + 1), C (F.coeff k) * (X ^ k %ₘ W) := by
    conv_lhs => rw [F.as_sum_range' (D + 1) (Nat.lt_succ_of_le hF.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modByMonicHom_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [hsplit]
  have w220495 : ∀ k ∈ Finset.range (D + 1), v686540 d (b + (g + 1) * D + 1) (C (F.coeff k) * (X ^ k %ₘ W)) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, fun j => ?_⟩
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      by_cases w537358 : W = 1
      · subst w537358; simp
      · exact (natDegree_modByMonic_le _ hW).trans hWs.1
    · rw [coeff_C_mul]
      have h1 := w439130.V.w618655.v074912.w574888 σ g k W hW (fun i => hWs.2 i) j
      refine w175792 (w558296 (hF.2 k) h1) ?_
      have : (g + 1) * k ≤ (g + 1) * D := Nat.mul_le_mul_left _ hk'
      omega
  have := w067796 _ _ w220495
  rw [Finset.card_range] at this
  exact w587752 this le_rfl (by omega)

end w439130.v262029.w988133.v645707.w764083
