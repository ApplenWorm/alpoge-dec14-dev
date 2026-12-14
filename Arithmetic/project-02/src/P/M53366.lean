import P.M51156
import P.M48751
import P.M15831
import P.M64458
import P.M91104
import P.M83746
import P.M28704

noncomputable section
namespace w439130.w777336
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w056610.w637777
open w439130.w966260.w930355 (v721114 w526300)
open w439130.w966260.w930355.w161731 (w423254 w187810 w856059 w748342 w192587
  w289370)
open Fintype (card)

namespace w198152

theorem w204644 {L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} :
    w854558 (size L) y x ↔ v686540 2 L y x := Iff.rfl

theorem w071623 {g b : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hgb : g ≤ b) (h : v992012 g P) :
    v721114 2 b P :=
  ⟨h.1.trans hgb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hgb)⟩

theorem w441432 {g L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (hg : g ≤ size L)
    (h : w854558 g y x) : v686540 2 L y x :=
  w204644.1 (w968506 hg h)

theorem w704199 (L c : ℕ) : size (L + c) = size L ^ 2 ^ c := by
  unfold size
  rw [pow_add, pow_mul]

theorem w629753 {g L : ℕ} (h : ∀ k < L, ¬ g ≤ size k) : size L ≤ (g + 2) ^ 2 := by
  cases L with
  | zero =>
    have h0 : size 0 = 2 := by simp [size]
    rw [h0]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  | succ k =>
    have hk := h k (Nat.lt_succ_self k)
    rw [w356709.w642000]
    have hk' : size k ≤ g + 2 := by omega
    nlinarith

theorem w247468 (g : ℕ) : ∃ L, g ≤ size L ∧ size L ≤ (g + 2) ^ 2 := by
  classical
  have ex : ∃ L, g ≤ size L := ⟨g, v986156 g⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, w629753 fun k hk => Nat.find_min ex hk⟩

theorem w972417 {a g L c : ℕ} (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) :
    size (L + c) ≤ w127987 a g := by
  have h5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have hc' : c + 1 ≤ 10 ^ 5 * (a + 1) := by rw [h5]; omega
  rw [w704199, w127987]
  calc size L ^ 2 ^ c ≤ ((g + 2) ^ 2) ^ 2 ^ c := Nat.pow_le_pow_left hL _
    _ = (g + 2) ^ 2 ^ (c + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (g + 2) ^ 2 ^ (10 ^ 5 * (a + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hc')

theorem w384209 {a g L c : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) (h : v686540 2 (L + c) y x) :
    w854558 (w127987 a g) y x :=
  w968506 (w972417 hL hc) (w204644.2 h)

theorem w568420 (a : ℕ) : w353121 (a + 3) 1 = 1000 * (a + 4) := by
  unfold w353121
  ring

theorem w550174 (a : ℕ) : (a + 2) ^ 2 + 4 ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ 2 (k + 3)]
    nlinarith [ih]

theorem w113725 {m a : ℕ} (h : m ≤ (a + 2) ^ 2) : m ≤ 2 ^ (a + 3) :=
  h.trans ((Nat.le_add_right _ 4).trans (w550174 a))

theorem w669383 {ι : Type} (i : ι) : w526300 (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, w289370]
  rfl

theorem w077290 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    w526300 (rename f P) = w526300 P := by
  classical
  unfold w526300
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem v566596 {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    w526300 (u • P) = w526300 P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, w423254, totalDegree_neg]
    exact ⟨rfl, rfl⟩

theorem w843185 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, w526300 (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    w526300 M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [Matrix.det_apply]
  constructor
  · refine (w856059 _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, w526300 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(v566596 _ _).1]
          exact (w192587 _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(v566596 _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

theorem w155320 {L s : ℕ} {K : Type} [CommRing K] (T : Fin s → K) (i : Fin s) : v686540 2 L T (T i) := by
  refine ⟨X none - X (some i), ?_, ⟨?_, ?_⟩, by simp⟩
  · refine sub_ne_zero.mpr fun h => (Option.some_ne_none i).symm ?_
    exact X_injective (σ := Option (Fin s)) (R := ℤ) h
  · have h1 : (X none - X (some i) : MvPolynomial (Option (Fin s)) ℤ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
    exact h1.trans ((by norm_num : 1 ≤ 2).trans (w366709 L))
  · rw [sub_eq_add_neg]
    refine (w187810 _ _).trans ?_
    rw [w423254, w669383, w669383]
    exact (Nat.pow_le_pow_right (by norm_num) (w366709 L)).trans' (by norm_num)

theorem w256015 {L : ℕ} {τ K : Type} [Field K] {y : τ → K} {v : K} (h : v686540 2 L y v) :
    v686540 2 (L + 1) y v⁻¹ := by
  refine w204644.1 (w968506 ?_ (v074912.w358923.w794293 y (size L) v (w204644.2 h)))
  rw [w356709.w642000]
  exact Nat.mul_le_mul_right _ (w366709 L)

theorem w916591 (hS : w395949) {a L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K}
    (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (ha : 1 ≤ a) (w073567 : a ≤ L) (hι : card ι ≤ 2 ^ a) {w : ι → K}
    (hw : ∀ l, v686540 2 L T (w l)) {A B : MvPolynomial ι ℤ} (hA : v721114 2 (size L) A) (hB : v721114 2 (size L) B)
    (hB0 : aeval w B ≠ 0) {x : K} (hx : aeval w B * x = aeval w A) :
    v686540 2 (L + 2 * w353121 a 1 + 1) T x := by
  have law := hS a 2 L s K ι T w hT hs w073567 le_rfl hι hw
  have hu := law.1 A hA
  have w573381 := w256015 (law.1 B hB)
  let v : Fin 2 → K := ![aeval w A, (aeval w B)⁻¹]
  have hv' : ∀ l, v686540 2 (L + w353121 a 1 + 1) T (v l) := by
    intro l
    fin_cases l
    · exact w356709.w587752 (by norm_num) (by omega) hu
    · exact w573381
  have h2 : card (Fin 2) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num)
  have w997294 := hS a 2 (L + w353121 a 1 + 1) s K (Fin 2) T v hT hs (by omega) le_rfl h2 hv'
  have w387345 : v721114 2 (size (L + w353121 a 1 + 1)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
      exact w366709 _
    · refine (w748342 _ _).trans ?_
      rw [w669383, w669383]
      exact Nat.one_le_two_pow
  have h := w997294.1 _ w387345
  have he : aeval v (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = x := by
    simp only [map_mul, aeval_X, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hx, mul_comm (aeval w B) x, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
  rw [he] at h
  exact w356709.w587752 (by norm_num) (by omega) h

end w198152

open w198152 in
theorem w561113 : w777336.w198152 := by
  intro hS a K _ _ n z hz hn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g ι _ w x hι hw ⟨A, B, hA, hB, hB0, hx⟩
    obtain ⟨w763331, hg, w262360⟩ := w247468 g
    have w977443 : g ≤ size (w763331 + (a + 3)) := hg.trans (w666759 (by omega))
    have h := w916591 hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ w763331 + (a + 3))
      (w113725 hι) (fun l => w441432 w977443 (hw l)) (w071623 w977443 hA)
      (w071623 w977443 hB) hB0 hx
    rw [w568420, show w763331 + (a + 3) + 2 * (1000 * (a + 4)) + 1 = w763331 + (a + 4 + 2000 * (a + 4)) by ring] at h
    exact w384209 w262360 (by omega) h
  ·
    intro g ι _ y x hy hyg hx halg
    obtain ⟨w763331, hg, w262360⟩ := w247468 g
    have w977443 : g ≤ size (w763331 + (a + 3)) := hg.trans (w666759 (by omega))
    have hc := w856814.v728609 hz hy
    have law := hS (a + 3) 2 (w763331 + (a + 3)) n K ι z y hz (by omega) (by omega) le_rfl
      (w113725 (by nlinarith)) (fun l => w441432 w977443 (hyg l))
    have h := law.2 x (w441432 w977443 hx) hy halg
    rw [w568420, show w763331 + (a + 3) + 1000 * (a + 4) = w763331 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact w384209 w262360 (by omega) h
  ·
    intro g M hM
    obtain ⟨w763331, hg, w262360⟩ := w247468 g
    have w977443 : g ≤ size (w763331 + (a + 3)) := hg.trans (w666759 (by omega))
    let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := Matrix.of fun i j => X (i, j)
    have hb := w843185 P fun i j => by simp only [P, Matrix.of_apply, w669383, totalDegree_X, le_refl, and_self]
    have hnn : n * n ≤ size (w763331 + (a + 3)) :=
      calc n * n ≤ size n * size n := Nat.mul_le_mul (v986156 n) (v986156 n)
        _ = size (n + 1) := (w356709.w642000 n).symm
        _ ≤ size (w763331 + (a + 3)) := w666759 (by omega)
    have w387345 : v721114 2 (size (w763331 + (a + 3))) P.det := by
      rw [Fintype.card_fin] at hb
      refine ⟨hb.2.trans ((v986156 n).trans (w666759 (by omega))), hb.1.trans ?_⟩
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
        _ ≤ 2 ^ size (w763331 + (a + 3)) := Nat.pow_le_pow_right (by norm_num) hnn
    have hcard : card (Fin n × Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact w113725 ((Nat.mul_le_mul (by omega : n ≤ a + 2) (by omega : n ≤ a + 2)).trans_eq (sq _).symm)
    have law := hS (a + 3) 2 (w763331 + (a + 3)) n K (Fin n × Fin n) z (fun p => M p.1 p.2) hz (by omega) (by omega)
      le_rfl hcard (fun p => w441432 w977443 (hM p.1 p.2))
    have h := law.1 _ w387345
    have he : aeval (fun p : Fin n × Fin n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rw [he, w568420, show w763331 + (a + 3) + 1000 * (a + 4) = w763331 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact w384209 w262360 (by omega) h
  ·
    intro g D x hDz hx
    obtain ⟨w763331, hg, w262360⟩ := w247468 g
    have w977443 : g ≤ size (w763331 + (a + 3)) := hg.trans (w666759 (by omega))
    obtain ⟨Q, hQ, w307765, w146387⟩ := w356709.w061442 hz.1 (le_refl 2) (w441432 w977443 hx)
    set S := size (w763331 + (a + 3) + 1) with w677583
    have hS2 : 2 ≤ S := w366709 _
    have hnS : n ≤ S := (by omega : n ≤ w763331 + (a + 3) + 1).trans (v986156 _)
    have hR : ∀ o, (pderiv o Q).totalDegree ≤ S ∧ w526300 (pderiv o Q) ≤ S * 2 ^ S := fun o => by
      simpa using w356709.w876886 o hQ 1
    let u : Option (Fin n) ⊕ Fin n → K := Sum.elim (fun o => o.elim x z) fun i => D (z i)
    let B : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ := rename Sum.inl (pderiv none Q)
    let A : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ :=
      -∑ i, rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i)
    have huB : aeval u B = aeval (fun o : Option (Fin n) => o.elim x z) (pderiv none Q) := by
      simp only [B, aeval_rename]
      rfl
    have w598513 : aeval u A =
        -∑ i, aeval (fun o : Option (Fin n) => o.elim x z) (pderiv (some i) Q) * D (z i) := by
      simp only [A, map_neg, map_sum, map_mul, aeval_rename, aeval_X]
      rfl
    have hchain := w356709.w936188 D (fun o : Option (Fin n) => o.elim x z) Q
    rw [w307765, map_zero, Fintype.sum_option] at hchain
    simp only [Option.elim_none, Option.elim_some] at hchain
    have hrel : aeval u B * D x = aeval u A := by
      rw [w598513, huB]
      linear_combination -hchain
    have hw : ∀ j, v686540 2 (w763331 + (a + 3) + 1 + 1) z (u j) := by
      rintro ((_ | i) | i)
      · exact w441432 (w977443.trans (w666759 (by omega))) hx
      · exact w155320 z i
      · exact w441432 (w977443.trans (w666759 (by omega))) (hDz i)
    have hBs : v721114 2 (size (w763331 + (a + 3) + 1 + 1)) B := by
      refine w356709.w723486 ⟨(hR none).1.trans (w666759 (by omega)), (hR none).2.trans ?_⟩
        Sum.inl_injective
      simpa using w356709.w698522 (L := w763331 + (a + 3) + 1) (k := 1) (le_refl 2) (by omega)
    have hAs : v721114 2 (size (w763331 + (a + 3) + 1 + 1)) A := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_neg, w356709.w642000 (w763331 + (a + 3) + 1)]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have := (totalDegree_rename_le (Sum.inl : Option (Fin n) → Option (Fin n) ⊕ Fin n)
          (pderiv (some i) Q)).trans (hR (some i)).1
        nlinarith
      · rw [w423254]
        refine (w856059 _ _).trans ?_
        calc ∑ i, w526300 (rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i))
            ≤ ∑ _i : Fin n, S * 2 ^ S :=
              Finset.sum_le_sum fun i _ => (w748342 _ _).trans (by
                rw [w669383, mul_one, w077290 Sum.inl_injective]
                exact (hR _).2)
          _ = n * (S * 2 ^ S) := by simp
          _ ≤ S ^ 2 * 2 ^ S := by
              rw [sq, mul_assoc]
              exact Nat.mul_le_mul_right _ hnS
          _ ≤ 2 ^ size (w763331 + (a + 3) + 1 + 1) := w356709.w698522 (le_refl 2) hS2
    have hcard : card (Option (Fin n) ⊕ Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      exact w113725 (by nlinarith)
    have hB0 : aeval u B ≠ 0 := by
      rw [huB]
      exact w146387
    have h := w916591 hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ w763331 + (a + 3) + 1 + 1)
      hcard hw hAs hBs hB0 hrel
    rw [w568420, show w763331 + (a + 3) + 1 + 1 + 2 * (1000 * (a + 4)) + 1 = w763331 + (a + 6 + 2000 * (a + 4)) by ring]
      at h
    exact w384209 w262360 (by omega) h

end w439130.w777336
