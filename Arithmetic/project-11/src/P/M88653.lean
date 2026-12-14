import P.M84950
import P.M08536

section

noncomputable section
namespace w403962.w179356.v298554.w845110
open w439130 w439130.V MvPolynomial w439130.V.w618655

def w406320 (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j + 1 => w456168 A (w406320 A j) + 2

def w455570 (m c : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | r + 1 => (2 * w455570 m c r + 2) ^ c

theorem w285843 (A L : ℕ) : L + 3 ≤ w456168 A L := by
  unfold w456168 w820376.w552837.w289288
  have h : 0 < 10 ^ 12 * (2 ^ (4 * A + 4) + 1) ^ 3 * 1 := by positivity
  calc L + 3 = 1 * (L + 2 + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem w558006 (A L : ℕ) : w456168 A L + 5 ≤ 2 ^ (12 * A + 56) * (L + 3) := by
  unfold w456168 w820376.w552837.w289288
  have e : 2 ^ (12 * A + 56) = 17592186044416 * (2 ^ (4 * A + 4)) ^ 3 := by
    rw [← pow_mul, show (17592186044416 : ℕ) = 2 ^ 44 by norm_num, ← pow_add]
    congr 1
    ring
  rw [e]
  have hP : 1 ≤ 2 ^ (4 * A + 4) := Nat.one_le_two_pow
  generalize 2 ^ (4 * A + 4) = P at hP ⊢
  have h1 : (P + 1) ^ 3 ≤ 8 * P ^ 3 :=
    calc (P + 1) ^ 3 ≤ (2 * P) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * P ^ 3 := by ring
  have h2 : 0 < P ^ 3 * (L + 3) := Nat.mul_pos (pow_pos hP 3) (Nat.succ_pos _)
  have h3 : 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) ≤ 8000000000000 * (P ^ 3 * (L + 3)) := by
    have h := Nat.mul_le_mul_right (L + 3) (Nat.mul_le_mul_left (10 ^ 12) h1)
    calc _ = 10 ^ 12 * (P + 1) ^ 3 * (L + 3) := by ring
      _ ≤ 10 ^ 12 * (8 * P ^ 3) * (L + 3) := h
      _ = _ := by ring
  have h4 : 17592186044416 * P ^ 3 * (L + 3) = 17592186044416 * (P ^ 3 * (L + 3)) := by ring
  rw [h4]
  generalize 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) = U at h3 ⊢
  generalize P ^ 3 * (L + 3) = Q at h2 h3 ⊢
  omega

theorem w749913 (A j : ℕ) : w406320 A j + 3 ≤ w406320 A (j + 1) := by
  have h := w285843 A (w406320 A j)
  simp only [w406320]
  omega

theorem w173439 (A : ℕ) : Monotone (w406320 A) :=
  monotone_nat_of_le_succ fun j => by have := w749913 A j; omega

theorem w849660 (A j : ℕ) : A ≤ w406320 A j := w173439 A (Nat.zero_le j)

theorem w590294 (A j : ℕ) : w406320 A j + 3 ≤ 2 ^ ((12 * A + 56) * j) * (A + 3) := by
  induction j with
  | zero => simp [w406320]
  | succ j ih =>
    calc w406320 A (j + 1) + 3 = w456168 A (w406320 A j) + 5 := by simp only [w406320]
      _ ≤ 2 ^ (12 * A + 56) * (w406320 A j + 3) := w558006 A        _
      _ ≤ 2 ^ (12 * A + 56) * (2 ^ ((12 * A + 56) * j) * (A + 3)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem w760590 (A : ℕ) : w406320 A A + A + 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
  have h1 := w590294 A A
  have h2 : A + 2 < 2 ^ (A + 2) := Nat.lt_two_pow_self
  have h3 : A < 2 ^ A := Nat.lt_two_pow_self
  have h4 : 2 ^ A ≤ 2 ^ ((12 * A + 56) * A + A + 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h5 : 2 ^ ((12 * A + 56) * A) * (A + 3) ≤ 2 ^ ((12 * A + 56) * A + A + 2) := by
    rw [add_assoc, pow_add]
    exact Nat.mul_le_mul_left _ h2
  have w911673 : 2 ^ ((12 * A + 56) * A + A + 2) * 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have h7 := h1.trans h5
  clear h1 h5
  generalize 2 ^ ((12 * A + 56) * A + A + 2) = P at h4 w911673 h7
  generalize 2 ^ (100 * (A + 1) ^ 2) = Q at w911673
  generalize 2 ^ A = R at h3 h4
  omega

theorem w926646 (m c : ℕ) (hc : c ≠ 0) : ∀ r, m < w455570 m c r
  | 0 => Nat.lt_succ_self m
  | r + 1 => (w926646 m c hc r).trans_le
      ((by omega : w455570 m c r ≤ 2 * w455570 m c r + 2).trans (Nat.le_self_pow hc _))

theorem w121140 (q c : ℕ) (hc : 2 ≤ c) : 4 * q ≤ (2 * q + 2) ^ c :=
  calc 4 * q ≤ (2 * q + 2) ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem w272329 (m c : ℕ) (hc : 1 ≤ c) : ∀ r, w455570 m c r + 1 ≤
    (m + 2) ^ (3 * c) ^ r
  | 0 => by
    show m + 1 + 1 ≤ (m + 2) ^ (3 * c) ^ 0
    rw [pow_zero, pow_one]
  | r + 1 => by
    have ih := w272329 m c hc r
    have e1 : 1 ≤ (3 * c) ^ r := Nat.one_le_pow _ _ (by omega)
    have hY : 2 ≤ m + 2 := by omega
    show (2 * w455570 m c r + 2) ^ c + 1 ≤ _
    rw [pow_succ (3 * c) r]
    generalize w455570 m c r = q at ih
    generalize (3 * c) ^ r = e at ih e1
    generalize m + 2 = Y at hY ih
    have a : 2 * q + 2 ≤ Y ^ (e + 1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (Y ^ e) hY
      omega
    have b : (2 * q + 2) ^ c ≤ Y ^ ((e + 1) * c) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left a c
    have p : 1 ≤ (2 * q + 2) ^ c := Nat.one_le_pow _ _ (by omega)
    have d : 2 * Y ^ ((e + 1) * c) ≤ Y ^ ((e + 1) * c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hY
    have f : Y ^ ((e + 1) * c + 1) ≤ Y ^ (e * (3 * c)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

theorem w018815 (A : ℕ) : (3 * 2 ^ 2 ^ w406320 A A) ^ A ≤ w836093 A := by
  have hL := w760590 A
  have e : w836093 A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize w406320 A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  have h1 : 3 * 2 ^ 2 ^ L ≤ 2 ^ (2 ^ L + 2) := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h2 : (2 ^ L + 2) * A ≤ 2 ^ (L + 2 + A) := by
    rw [pow_add, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have h := Nat.one_le_two_pow (n := L)
    have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    generalize 2 ^ L = P at h
    generalize 2 ^ A = Q at hA
    nlinarith [Nat.mul_le_mul (show P + 2 ≤ 4 * P by omega) hA]
  have h3 : L + 2 + A ≤ 2 ^ N := by omega
  calc (3 * 2 ^ 2 ^ L) ^ A ≤ (2 ^ (2 ^ L + 2)) ^ A := Nat.pow_le_pow_left h1 A
    _ = 2 ^ ((2 ^ L + 2) * A) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 2 + A) := Nat.pow_le_pow_right two_pos h2
    _ ≤ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h3)

theorem w955036 (A : ℕ) : 2 ^ 2 ^ w406320 A A ≤ w836093 A := by
  have hL := w760590 A
  have e : w836093 A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize w406320 A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem w570383 {F s : ℕ} (hs : s ≤ F) : (2 ^ 2 ^ F * s + 1 + 1) ^ 2 ≤ 2 ^ 2 ^ (F + 2) := by
  have h1 : s + 2 ≤ 2 ^ 2 ^ F := by
    have a : F < 2 ^ F := Nat.lt_two_pow_self
    have b : 2 ^ F < 2 ^ 2 ^ F := Nat.lt_two_pow_self
    omega
  have e : (2 ^ 2 ^ F * 2 ^ 2 ^ F) ^ 2 = 2 ^ 2 ^ (F + 2) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    rw [pow_add 2 F 2]
    ring
  rw [← e]
  have hK : 1 ≤ 2 ^ 2 ^ F := Nat.one_le_two_pow
  generalize 2 ^ 2 ^ F = K at h1 hK
  exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left K h1]) 2

theorem w920146 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : w759676.v721114 X b P)
    (hX : 1 ≤ X)
    (w477127 : X ≤ X') (hb : b ≤ b') : w759676.v721114 X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left w477127 b'))⟩

theorem w723486 {X b : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ}
    (h : w759676.v721114 X b P) : w759676.v721114 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have e : w526300 (rename f P) = w526300 P := by
    unfold w526300
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h =>
        Finsupp.mapDomain_injective hf h]
    exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
  exact (show w759676.w526300 (rename f P) = w759676.w526300 P from e) ▸ h.2

theorem w652693 {X b b' s : ℕ} {u : Fin s → ℚ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : w759676.w739731 X b u) : w759676.w739731 X b' u := by
  obtain ⟨H, H0, hH, he⟩ := h
  exact ⟨H, H0, w920146 hH hX le_rfl hb, he⟩

def v842903 {ι : Type} (T : Finset ι) : Fin T.card ↪ ι :=
  T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem w642104 {ι : Type} (T : Finset ι) (a : Fin T.card) : v842903 T a ∈ T := (T.equivFin.symm a).2

theorem w187971 {ι : Type} (T : Finset ι) : Finset.univ.map (v842903 T) = T := by
  ext x
  refine ⟨fun hx => ?_, fun hx => Finset.mem_map.2 ⟨T.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact w642104 T a
  · simp [v842903]

end w403962.w179356.v298554.w845110

namespace w403962.w179356.v298554
open w439130 w439130.V MvPolynomial w439130.V.w618655
open w845110 (w406320 w455570)

theorem w768484 : w845110 := by
  classical
  intro hC hS A m k ι Φ _ _ y ξ t J hA hk hξ hy w513829
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ 2 ^ w845110.w406320 A A := ⟨_, rfl⟩
  have c2 : 2 ≤ c := by
    rw [hc]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos
        (Nat.one_le_two_pow (n := w845110.w406320 A A)))
  have hP1 : c ≤ w836093 A := by rw [hc]; exact w845110.w955036 A
  have hP2 : (3 * c) ^ A ≤ w836093 A := by rw [hc]; exact w845110.w018815 A
  have w916902 : ∀ n ≤ w845110.w406320 A A, 2 ^ 2 ^ n ≤ c := fun n hn => by
    rw [hc]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hn)
  clear hc
  generalize w836093 A = E at w513829 hP1 hP2 ⊢
  have w920414 : ∀ r j (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (X : ℕ), j + r = A → T.card ≤ r →
      (∀ a, t a ∈ T) → 2 ≤ X → (∀ i, w759676.v721114 X (2 ^ 2 ^ w845110.w406320 A j) (ρ i)) →
          w991101 T ρ y →
      (w845110.w455570 m c r : ℝ) * Real.log X ≤ J → w598595 m E J (y ∘ t) ∨
        ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧ LinearIndependent ℚ v ∧ w427015 ξ y v (2 * J) := by
    intro r
    induction r with
    | zero =>
      intro j T ρ X _ hT ht
      exact absurd (Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩) (by omega)
    | succ r ih =>
      intro j T ρ X w693883 hT ht hX hρ hE w125360
      have hs : 0 < T.card := Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩
      have L1 : w845110.w406320 A (j + 1) ≤ w845110.w406320 A A :=
          w845110.w173439 A (by omega)
      have w043933 := w845110.w849660 A j
      have w931733 := w845110.w285843 A (w845110.w406320 A j)
      have hF : w456168 A (w845110.w406320 A j) + 2 ≤ w845110.w406320 A A := L1
      have q0 := w845110.w926646 m c (by omega) r
      have w702372 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have w795580 : 2 ^ 2 ^ w456168 A (w845110.w406320 A j) ≤ c := w916902 _ (by omega)
      have w413458 : 2 ^ 2 ^ (w456168 A (w845110.w406320 A j) + 2) ≤ c := w916902 _ hF
      have w974735 : (2 * w845110.w455570 m c r + 2) ^ 2 ^ 2 ^ w456168 A
          (w845110.w406320 A j) ≤
          w845110.w455570 m c (r + 1) :=
        Nat.pow_le_pow_right (by omega) w795580
      have h4 : 4 * w845110.w455570 m c r ≤ w845110.w455570 m c (r + 1) :=
          w845110.w121140 _ c c2
      have w110434 : ((4 * w845110.w455570 m c r : ℕ) : ℝ) ≤ w845110.w455570 m c
          (r + 1) := Nat.cast_le.2 h4
      push_cast at w110434
      have step := hS A (w845110.w406320 A j) (2 * w845110.w455570 m c r) X T.card
          ι Φ
          (w845110.v842903 T) ρ y ξ J hA w043933 hs
        hX hρ (by rw [w845110.w187971]; exact hE) hξ hy
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w974735) w702372) w125360)
      rcases step with ⟨v, w573381, hfr⟩ | hrel
      · right
        refine ⟨T.card, v, ?_, w573381, hfr⟩
        have h := Finset.card_le_card (s := Finset.univ.map t) (t := T) fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
          exact ht a
        simpa using h
      · obtain ⟨X', w477127, hX1, hX2⟩ := w759676.w095991.w894557 (J := J)
            (Q := w845110.w455570 m c r)
          ((Nat.zero_le m).trans_lt q0) hX (le_trans (mul_le_mul_of_nonneg_right w110434 w702372) w125360)
        have hX' : 2 ≤ X' := hX.trans w477127
        obtain ⟨H, H0, hH, w891873⟩ := w759676.w095991.w076696 hs
            (by omega) hX' hX2 hrel
        have hinj := (w845110.v842903 T).injective
        have hb : T.card ≤ w456168 A (w845110.w406320 A j) := by omega
        have hb2 := w845110.w570383 hb
        have cut := hC X' (2 ^ 2 ^ w456168 A (w845110.w406320 A j) * T.card + 1) k ι T ρ y t
            (rename (w845110.v842903 T) H)
          hX' hE (fun h => H0 (rename_injective _ hinj (h.trans (map_zero _).symm)))
          ((vars_rename _ H).trans fun x hx => by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
            exact w845110.w642104 T a)
          (w845110.w723486 hinj hH) (by rw [aeval_rename]; exact w891873)
        rcases cut with w098450 | ⟨j', w316469, w480825, R, hR, w745764⟩
        · left
          refine ⟨X', hX', le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q0.le)
            (Real.log_natCast_nonneg _)) hX1, w845110.w652693 (by omega) ?_ w098450⟩
          exact ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)).trans
              (hb2.trans (w413458.trans hP1))
        · refine ih (j + 1) (T.erase j') (Function.update ρ j' R) X' (by omega) ?_ ?_ hX' ?_ w745764 hX1
          · rw [Finset.card_erase_of_mem w316469]
            omega
          · exact fun a => Finset.mem_erase.2 ⟨fun h => w480825 ⟨a, h⟩, ht a⟩
          · intro i
            rw [Function.update_apply]
            split_ifs with hi
            · exact w845110.w920146 hR (by omega) le_rfl hb2
            · exact w845110.w920146 (hρ i) (by omega) w477127
                (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
                  (w845110.w173439 A (Nat.le_succ j))))
  have hQ : w845110.w455570 m c A + 1 ≤ (m + 2) ^ E :=
    (w845110.w272329 m c (by omega) A).trans
      (Nat.pow_le_pow_right (by omega) hP2)
  refine w920414 A 0 Finset.univ (fun _ => 0) 2 (by omega) (by rw [Finset.card_univ]; omega)
    (fun a => Finset.mem_univ _) le_rfl (fun _ => ⟨by simp, by simp [w759676.w526300]⟩)
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v w573381 _ => funext fun l =>
        w573381 l (Finset.mem_univ l)⟩ ?_
  have h2 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    rw [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc (w845110.w455570 m c A : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤
      w845110.w455570 m c A * 1 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ ((m + 2) ^ E : ℕ) := by rw [mul_one]; exact Nat.cast_le.2 (by omega)
    _ ≤ J := w513829

end w403962.w179356.v298554
