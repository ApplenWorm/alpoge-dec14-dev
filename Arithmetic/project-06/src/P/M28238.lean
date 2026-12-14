import P.M21329
import P.M48751

noncomputable section
namespace w439130.V.w121505
open NumberField Module Height w439130.V.v817492 w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230
open MvPolynomial
open w439130.w966260.w930355 (v721114)
open Fintype (card)

namespace w037203

section Norms
variable (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
include hL

private theorem w694509 (N : ℕ+) : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1

private theorem w708167 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg (w694509 hL w N)

private theorem w718956 (N M : ℕ+) :
    Real.log (w.bound (N * M)) = Real.log (w.bound N) + Real.log (w.bound M) := by
  rw [((hL F).2.1 w N M).2.1, Real.log_mul (zero_lt_one.trans_le (w694509 hL w N)).ne'
    (zero_lt_one.trans_le (w694509 hL w M)).ne']

private theorem w956827 (N : ℕ+) (k : ℕ) :
    Real.log (w.bound (N ^ k)) = k * Real.log (w.bound N) := by
  induction k with
  | zero =>
    have h := w718956 hL w 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [pow_succ, w718956 hL w, ih]
    push_cast
    ring

private theorem w616715 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (w694509 hL w N)) (w694509 hL w _)

private theorem w162656 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') :
    Real.log (w.bound (w630835 N S)) ≤ Real.log (w.bound (w630835 N S')) := by
  refine Real.log_le_log (zero_lt_one.trans_le (w694509 hL w _)) (w616715 hL w ?_)
  simp only [w630835, PNat.pow_coe, PNat.mul_coe]
  refine (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) S).trans (pow_dvd_pow _ h)
  simp only [v038148, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h)

private theorem v544192 {ι : Type} [Fintype ι] (f : ι → F) :
    w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem w812091 {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x 1).2.2.1 fun h => hx ((((hL F).1 w x 1).2.2.2.1).1 h.symm)

private theorem w335111 {ι : Type} (x : ι → F) : w625083 w x ≤ w.w370835 := by
  unfold w625083
  split_ifs
  · exact le_rfl
  · exact ((hL F).2.1 w 1 1).2.2.1

end Norms

private theorem w398164 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have h1 : v 1 = 1 := by rw [FinitePlace.coe_apply]; exact map_one _
  have hn : v (-y) = v y := by
    rw [FinitePlace.coe_apply, FinitePlace.coe_apply]
    exact AbsoluteValue.map_neg _ y
  have hle : v (1 + y) ≤ 1 :=
    (FinitePlace.add_le v 1 y).trans (by rw [h1]; exact max_le le_rfl hy.le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h2 := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, h1, hn] at h2
  exact absurd (h2.trans_lt (max_lt hlt hy)) (lt_irrefl 1)

private theorem w083346 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
    (N : ℕ+) {n : ℕ} (y : Fin n → F) (hy : ∀ i, w.norm (y i) ≤ w.bound N) (hy0 : ∀ i, y i ≠ 0) :
    ∃ S : Finset (Fin n), (∀ i, (if i ∈ S then 1 + y i else y i) ≠ 0) ∧
      ∑ i, Real.log (w.norm (if i ∈ S then 1 + y i else y i)) +
        w625083 w (fun i => if i ∈ S then 1 + y i else y i) ≤ (n + 1) * Real.log (w.bound N) := by
  have hB := w708167 hL w N
  by_cases hc : ∃ v : FinitePlace F, w = Sum.inr v ∧ w.bound N = 1
  · obtain ⟨v, rfl, hb1⟩ := hc
    set S : Finset (Fin n) := Finset.univ.filter fun i => v (y i) < 1 with hS
    have w313712 : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
      intro i
      by_cases hi : v (y i) < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hS] using hi))]
        exact w398164 v hi
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hS] using hi))]
        have h := hy i
        rw [hb1] at h
        exact le_antisymm h (not_lt.1 hi)
    refine ⟨S, fun i => FinitePlace.pos_iff.1 (by rw [w313712 i]; exact one_pos), ?_⟩
    have hch : w625083 (Sum.inr v : w877358 F) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
      unfold w625083
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_exists.2 fun i h => h (w313712 i)))]
    have hsum :
        ∑ i, Real.log (w877358.norm (Sum.inr v : w877358 F) (if i ∈ S then 1 + y i else y i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show w877358.norm (Sum.inr v : w877358 F) _ = v _ from rfl, w313712 i, Real.log_one]
    rw [hsum, hch]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hB
    linarith
  · refine ⟨∅, fun i => by simpa using hy0 i, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hsum : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound N) := by
      calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound N) :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (w812091 hL w (hy0 i)) (hy i)
        _ = n * Real.log (w.bound N) := by simp
    have hch : w625083 w (fun i => y i) ≤ Real.log (w.bound N) := by
      by_cases hb1 : w.bound N = 1
      · rcases w with v | v
        · unfold w625083
          split_ifs
          · exact hB
          · exact hB
        · exact absurd ⟨v, rfl, hb1⟩ hc
      · exact (w335111 hL w _).trans (((hL F).2.1 w N 1).2.2.2 hb1)
    linarith

private theorem w781394 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    w693344 D u * ∏ i, u i = v511422 D u := by
  have hj : v511422 D u = (Matrix.of fun a i => D a (u i)).det := by
    rw [v511422, ← Matrix.det_transpose]
    rfl
  have h : (Matrix.of fun a i => D a (u i)) = Matrix.of fun a i => u i * (D a (u i) / u i) := by
    ext a i
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_row u (Matrix.of fun a i => D a (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [hj, h, h', w693344, mul_comm]

private theorem w294747 (a k : ℕ) : 1000 * w353121 a k ≤ w353121 a (k + 1) := by
  rw [w441069]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem w534705 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.w131981 a X L k) (w073567 : a ≤ L') (hle : L' + w353121 a k' ≤ L + w353121 a k) :
    𝒢.w131981 a X L' k' :=
  ⟨h.1, w073567, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (w920146 (by have := h.2.2.1; omega) le_rfl (w666759 hle) hs)⟩

section w991617
variable (hR : w311652) {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {a L : ℕ}
include hR

private theorem w478783 {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {f : 𝒢.K} (hf : 𝒢.w799124 2 L₁ f) :
    𝒢.w799124 2 L₂ f :=
  (hR F 𝒢 0 2 L₁).1 2 L₂ f (by norm_num) le_rfl h hf

private theorem w762679 (w262821 : 𝒢.w131981 a 2 L 3) {f : 𝒢.K} (hf : 𝒢.w799124 2 L f)
    (k : Fin 𝒢.s) : 𝒢.w799124 2 (L + w353121 a 2) (𝒢.D k f) :=
  (hR F 𝒢 a 2 L).2.2.2.2.2.1 f (𝒢.D k) (𝒢.w594278 (by norm_num) w262821) hf
    fun i => ((hR F 𝒢 a 2 L).2.1 le_rfl).1.2 k i

private theorem w727271 (hsa : 𝒢.s ≤ a) (ha : 0 < a) (w073567 : a ≤ L) {f g : 𝒢.K}
    (hf : 𝒢.w799124 2 L f) (hg : 𝒢.w799124 2 L g) : 𝒢.w799124 2 (L + w353121 a 1) (f * g) :=
  w919850 𝒢 (hR F 𝒢 a 2 L).2.2.2.1 hsa ha w073567 le_rfl hf hg

omit hR in
private theorem w464676 (w149453 : w573378) (w262821 : 𝒢.w131981 a 2 L 3)
    (M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K) (hM : ∀ i j, 𝒢.w799124 2 (L + w353121 a 2 + w353121 a 1) (M i j)) :
    𝒢.w799124 2 (L + w353121 a 2 + w353121 a 1 + w353121 a 2) M.det := by
  have c2 : 1000 * w353121 a 2 ≤ w353121 a 3 := w294747 a 2
  have c1 : 1000 * w353121 a 1 ≤ w353121 a 2 := w294747 a 1
  have w073567 := w262821.2.1
  have h := w149453 F 𝒢 a 2 (L + w353121 a 2 + w353121 a 1) (w534705 w262821 (by omega) (by omega))
  exact (h.2.1 (Fin 𝒢.s) M (by simpa using w262821.1) hM).1

private theorem w458079 (w149453 : w573378) (w262821 : 𝒢.w131981 a 2 L 3) (ha : 0 < a)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.w799124 2 L (u i)) :
    𝒢.w799124 2 (L + w353121 a 2 + w353121 a 1 + w353121 a 2) (w693344 𝒢.D u) := by
  have hc := w216371 a 2
  have w073567 := w262821.2.1
  have h := w464676 𝒢 w149453 w262821 (Matrix.of fun k i => 𝒢.D k (u i) / u i) fun k i => by
    have hinv := ((hR F 𝒢 a 2 L).2.2.2.2.1 (u i) (𝒢.w594278 (by norm_num) w262821) (hu i)).2
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact w727271 hR 𝒢 w262821.1 ha (by omega) (w762679 hR 𝒢 w262821 (hu i) k)
      (w478783 hR 𝒢 (by omega) hinv)
  exact h

private theorem w267906 (w149453 : w573378) (w262821 : 𝒢.w131981 a 2 L 3)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.w799124 2 L (u i)) :
    𝒢.w799124 2 (L + w353121 a 2 + w353121 a 1 + w353121 a 2) (v511422 𝒢.D u) := by
  have h := w464676 𝒢 w149453 w262821 (Matrix.of fun i k => 𝒢.D k (u i)) fun i k =>
    w478783 hR 𝒢 (by omega) (w762679 hR 𝒢 w262821 (hu i) k)
  exact h

end w991617

end w037203

open w037203 in
theorem w938299 : w037203 := by
  intro hPL hR w149453 w790002 F _ _ 𝒢 a L s t b w N w262821 ht hb w895881
  dsimp only
  unfold Germ.w746658
  have hsa : 𝒢.s ≤ a := w262821.1
  have w073567 : a ≤ L := w262821.2.1
  have c1 : 1000 * w353121 a 1 ≤ w353121 a 2 := w294747 a 1
  have c2 : 1000 * w353121 a 2 ≤ w353121 a 3 := w294747 a 2
  have w915672 : 1000 * w353121 a 3 ≤ w353121 a 4 := w294747 a 3
  have w905775 : 1000 * w353121 a 4 ≤ w353121 a 5 := w294747 a 4
  have c0 := w216371 a 1
  have hc0 : w353121 a 0 = 1 := by simp [w353121]
  have w660319 : 𝒢.w131981 a 2 (L + w353121 a 2 + w353121 a 1 + w353121 a 2 + w353121 a 1) 0 :=
    w534705 w262821 (by omega) (by omega)
  have w351366 := w162656 hPL w N (w666759
    (show L + w353121 a 2 + w353121 a 1 + w353121 a 2 + w353121 a 1 + w353121 a 4 ≤ L + w353121 a 5 by omega))
  have hN' : Real.log (w.bound (N ^ (𝒢.s + 1) * w630835 N (size (L + w353121 a 5)))) =
      (𝒢.s + 1) * Real.log (w.bound N) + Real.log (w.bound (w630835 N (size (L + w353121 a 5)))) := by
    rw [w718956 hPL w, w956827 hPL w]
    push_cast
    ring
  have hB := w708167 hPL w N
  have hB' := mul_nonneg (by positivity : (0 : ℝ) ≤ 𝒢.s + 1) hB
  have hΛ := w694509 hPL w
    (w630835 N (size (L + w353121 a 2 + w353121 a 1 + w353121 a 2 + w353121 a 1 + w353121 a 4)))
  have htT : ∀ j, 𝒢.w799124 2 (L + w353121 a 2 + w353121 a 1 + w353121 a 2 + w353121 a 1) (t j) :=
    fun j => w478783 hR 𝒢 (by omega) (ht j)
  have w203463 : b ∈ 𝒢.z.A := hb.1
  have htA : ∀ j, t j ∈ 𝒢.z.A := fun j => (ht j).1
  have w239942 := (hPL F).1 w
  have w510773 : w.norm 0 = 0 := ((w239942 0 0).2.2.2.1).2 rfl
  refine ⟨fun Φ hΦ w725415 w942945 w661898 => ?_, fun w725415 hO => ?_⟩
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at w725415
      omega
    have : Fintype Φ := hΦ.fintype
    have hcard : card (Fin s) + card (Fin 𝒢.s → Φ) ≤ a := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.toFinset_card,
        ← Set.ncard_eq_toFinset_card']
      exact w725415
    have hsize : ∀ j : Fin 𝒢.s → Φ, 𝒢.w799124 2 (L + w353121 a 2 + w353121 a 1 + w353121 a 2 + w353121 a 1)
        (b * w693344 𝒢.D fun i => (j i : 𝒢.K)) := fun j =>
      w727271 hR 𝒢 hsa ha (by omega) (w478783 hR 𝒢 (by omega) hb)
        (w458079 hR 𝒢 w149453 w262821 ha fun i => w942945 _ (j i).2)
    obtain ⟨j, hj0, hj⟩ := w790002 F (Fin s) (Fin 𝒢.s → Φ) 𝒢 a _ t
      (fun j => b * w693344 𝒢.D fun i => (j i : 𝒢.K)) w660319 hcard htT hsize
      (fun O hO => by
        obtain ⟨u, hu, h1⟩ := w661898 O hO
        exact ⟨fun i => ⟨u i, hu i⟩, h1⟩) w N w895881
    set u : Fin 𝒢.s → 𝒢.K := fun i => (j i : 𝒢.K) with hu
    have w817069 : w693344 𝒢.D u ∈ 𝒢.z.A := (w458079 hR 𝒢 w149453 w262821 ha fun i => w942945 _ (j i).2).1
    have w632629 : w693344 𝒢.D u ≠ 0 := right_ne_zero_of_mul hj0
    rw [v939105 𝒢.z w203463 w817069, (w239942 _ _).1] at hj
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val (w693344 𝒢.D u)) := by
      by_contra h
      push Not at h
      exact absurd (hj.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have w055743 : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (w239942 _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have w588781 : 0 < w.norm (𝒢.z.val (w693344 𝒢.D u)) := lt_of_le_of_ne (w239942 _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have w463900 := Real.log_le_log one_pos hj
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul w055743.ne' w588781.ne']
      at w463900
    refine ⟨u, fun i => (j i).2, w632629, ?_⟩
    have hch := w335111 hPL w (𝒢.z.val ∘ u)
    rw [hN']
    linarith
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at w725415
      omega
    have hcard : card (Fin s) + card (Fin 𝒢.s → Fin s) ≤ a := by
      simpa [Fintype.card_fun, Fintype.card_fin] using w725415
    obtain ⟨I, hI0, hI⟩ := w790002 F (Fin s) (Fin 𝒢.s → Fin s) 𝒢 a _ t
      (fun I => b * v511422 𝒢.D (t ∘ I)) w660319 hcard htT
      (fun I => w727271 hR 𝒢 hsa ha (by omega) (w478783 hR 𝒢 (by omega) hb)
        (w267906 hR 𝒢 w149453 w262821 fun i => ht (I i))) hO w N w895881
    set J := v511422 𝒢.D (t ∘ I) with w513829
    have w817069 : J ∈ 𝒢.z.A := (w267906 hR 𝒢 w149453 w262821 fun i => ht (I i)).1
    have w632629 : J ≠ 0 := right_ne_zero_of_mul hI0
    have w846707 : ∀ i, t (I i) ≠ 0 := fun i h0 => w632629 (by
      rw [w513829, v511422]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun k => by simp [h0])
    rw [v939105 𝒢.z w203463 w817069, (w239942 _ _).1] at hI
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val J) := by
      by_contra h
      push Not at h
      exact absurd (hI.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have w055743 : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (w239942 _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have w588781 : 0 < w.norm (𝒢.z.val J) := lt_of_le_of_ne (w239942 _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have w463900 := Real.log_le_log one_pos hI
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul w055743.ne' w588781.ne']
      at w463900
    have hzJ : 𝒢.z.val J ≠ 0 := fun h => by rw [h, w510773] at w588781; exact lt_irrefl _ w588781
    have w802652 : w693344 𝒢.D (t ∘ I) ∈ 𝒢.z.A :=
      (w458079 hR 𝒢 w149453 w262821 ha fun i => ht (I i)).1
    have hy0 : ∀ i, 𝒢.z.val (t (I i)) ≠ 0 := by
      have w728137 : 𝒢.z.val J = 𝒢.z.val (w693344 𝒢.D (t ∘ I)) * ∏ i, 𝒢.z.val (t (I i)) := by
        rw [w513829, ← w781394 𝒢.D (t ∘ I) w846707,
          v939105 𝒢.z w802652 (w427006 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).1,
          (w427006 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).2]
        rfl
      rw [w728137] at hzJ
      exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzJ) i (Finset.mem_univ i)
    obtain ⟨S, hS0, w105017⟩ := w083346 hPL w N (fun i => 𝒢.z.val (t (I i)))
      (fun i => w895881 (I i)) hy0
    set u : Fin 𝒢.s → 𝒢.K := fun i => if i ∈ S then 1 + t (I i) else t (I i) with hu
    have w598513 : ∀ i, u i ∈ 𝒢.z.A := fun i => by
      simp only [hu]
      split_ifs
      · exact 𝒢.z.A.add_mem 𝒢.z.A.one_mem (htA _)
      · exact htA _
    have w107972 : 𝒢.z.val ∘ u =
        fun i => if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)) := by
      funext i
      simp only [Function.comp_apply, hu]
      split_ifs
      · rw [v854966 𝒢.z 𝒢.z.A.one_mem (htA _), v511997]
      · rfl
    have w135205 : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => by
      have h := congrFun w107972 i
      simp only [Function.comp_apply] at h
      rw [h]
      exact hS0 i
    have hu0 : ∀ i, u i ≠ 0 := fun i h0 => w135205 i (by rw [h0, v767216])
    have w083319 : v511422 𝒢.D u = J := by
      rw [w513829, v511422, v511422]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hu, Function.comp_apply]
      split_ifs <;> simp
    have w036682 : w693344 𝒢.D u * ∏ i, u i = J := (w781394 𝒢.D u hu0).trans w083319
    have w034449 : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu0 i
    have w826553 : w693344 𝒢.D u ∈ 𝒢.z.A := by
      rw [eq_div_of_mul_eq w034449 w036682, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      exact 𝒢.z.A.mul_mem w817069 (𝒢.z.A.prod_mem fun i _ => 𝒢.isLocal _ (w598513 i) (w135205 i))
    have w823810 : w693344 𝒢.D u ≠ 0 := fun h0 => w632629 (by rw [← w036682, h0, zero_mul])
    have w087302 : 𝒢.z.val J = 𝒢.z.val (w693344 𝒢.D u) * ∏ i, 𝒢.z.val (u i) := by
      rw [← w036682, v939105 𝒢.z w826553 (w427006 𝒢.z Finset.univ _ fun i _ => w598513 i).1,
        (w427006 𝒢.z Finset.univ _ fun i _ => w598513 i).2]
    have w147078 : 𝒢.z.val (w693344 𝒢.D u) ≠ 0 := fun h => hzJ (by rw [w087302, h, zero_mul])
    have w273250 : Real.log (w.norm (𝒢.z.val J)) = Real.log (w.norm (𝒢.z.val (w693344 𝒢.D u))) +
        ∑ i, Real.log (w.norm (𝒢.z.val (u i))) := by
      rw [w087302, (w239942 _ _).1, v544192 hPL w, Real.log_mul (w812091 hPL w w147078).ne'
        (Finset.prod_ne_zero_iff.2 fun i _ => (w812091 hPL w (w135205 i)).ne'),
        Real.log_prod fun i _ => (w812091 hPL w (w135205 i)).ne']
    have hsum : ∑ i, Real.log (w.norm (𝒢.z.val (u i))) =
        ∑ i, Real.log (w.norm (if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)))) :=
      Finset.sum_congr rfl fun i _ => by rw [← Function.comp_apply (f := 𝒢.z.val), w107972]
    refine ⟨u, fun i => ?_, w823810, ?_⟩
    · simp only [hu]
      split_ifs
      · exact Or.inr ⟨I i, rfl⟩
      · exact Or.inl ⟨I i, rfl⟩
    · rw [w107972, hN']
      linarith

end w439130.V.w121505
