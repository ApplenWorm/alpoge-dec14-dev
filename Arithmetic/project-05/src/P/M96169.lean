module
public import P.M08333

@[expose] public section

namespace w439130.v447140.v804606
open Finset

theorem w765519 {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have w627888 : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [w627888, powersetCard_succ_insert (notMem_erase i univ), filter_union]
  have h1 : ((powersetCard (q + 1) (univ.erase i)).filter fun S => i ∈ S) = ∅ := by
    refine filter_eq_empty_iff.mpr fun S hS hiS => ?_
    exact notMem_erase i univ ((mem_powersetCard.mp hS).1 hiS)
  have h2 : (((powersetCard q (univ.erase i)).image (insert i)).filter fun S => i ∈ S) =
      (powersetCard q (univ.erase i)).image (insert i) :=
    filter_true_of_mem fun S hS => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS
      exact mem_insert_self i A
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro A hA B hB hAB
  have w050955 : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have w288007 : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert w050955, erase_insert w288007] using this

theorem w006635 {n p : ℕ} (φ : Fin n → ℝ) (S : w276674 n p) :
    ∑ a : Fin p, φ (w988794 n p (w637225 n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : w988794 n p (w637225 n p S) = S.1.orderEmbOfFin S.2 := by
    simp [w988794]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]

theorem w066112 {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (w988794 n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (w637225 n p).sum_comp]
  simp_rw [w006635]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, w765519 hp i, nsmul_eq_mul]
  simp only [mem_univ, if_true]

theorem w979221 {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := w979221 f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

theorem w947943 {n p : ℕ} (J : Finset (Fin n)) (w513829 : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin w513829 a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin w513829 b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin w513829).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := w979221 _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin w513829 ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega

theorem w715455 {n k p : ℕ} (hkp : k + p = n) (w578897 : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (w029106 : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (w513829 : J.card = p) (w562577 : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin w513829 a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin w513829 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, w028466, hik⟩ := w562577
    have hz : J.orderEmbOfFin w513829 0 = J.min' ⟨i, w028466⟩ :=
      orderEmbOfFin_zero w513829 (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i w028466
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin w513829 a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => w029106 _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := w947943 J w513829 a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin w513829 a.succ) := prod_nonneg fun a _ => w029106 _
  rw [← hk]
  calc f (J.orderEmbOfFin w513829 0) * (∏ a : Fin q, f (J.orderEmbOfFin w513829 a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact w029106 _
        · exact w029106 _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring

theorem w856547 (n s : ℕ) (I : Fin (n.choose s)) : Function.Injective (w988794 n s I) := by
  unfold w988794
  exact (Finset.orderEmbOfFin _ _).injective

theorem w976677 {n k : ℕ} (hk : k < n) (w578897 : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega

theorem w107149 {n p : ℕ} (hp : p ≤ n) : n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h

theorem w597325 (n d C₃ w075691 : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * w075691 + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + w075691 + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + w075691 + 1 := by have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg w075691 : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have w029106 : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + w075691 + 1
  set w128421 : ℝ := (d : ℝ) + 1
  set w511031 : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * w128421 * w511031
  have hcb : 1 ≤ cc * w128421 := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ w128421 * w511031 := one_le_mul_of_one_le_of_one_le hb hf
  have w146387 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have w894379 : cc ≤ Q := by
    have : cc * 1 ≤ cc * (w128421 * w511031) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : w511031 ≤ Q := by
    have : 1 * w511031 ≤ (cc * w128421) * w511031 := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have w103603 : w128421 * w511031 ≤ Q := by
    have : 1 * (w128421 * w511031) ≤ cc * (w128421 * w511031) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : w128421 ≤ Q := by
    have : w128421 * 1 ≤ w128421 * w511031 := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have w143865 : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left w894379 w143865
  have a2 : (n : ℝ) * (w128421 * w511031) ≤ n * Q := mul_le_mul_of_nonneg_left w103603 w143865
  have a3 : (n : ℝ) ^ 2 * w128421 ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have w560602 : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left w146387 (by linarith)
  have w531508 : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have w142267 : (n : ℝ) * w128421 * (n.factorial + n) = n * (w128421 * w511031) - n * w128421 + n ^ 2 * w128421 := by
    simp only [w511031]; ring
  have a7 : (0 : ℝ) ≤ n * w128421 := by positivity
  have w955566 : cc * (n + 2) ^ 2 * w128421 * w511031 = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [w955566]
  nlinarith

end w439130.v447140.v804606
