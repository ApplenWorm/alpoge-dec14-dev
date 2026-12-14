import Mathlib
import P.M55511
import P.M79770

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix

section w785992
variable {K : Type} [Field K] (v : Val K)

theorem w051342 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (v.w173738 _ _).trans (max_le ih (by simp))

theorem w712016 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using w051342 v k
  · simpa using w051342 v k

theorem w715493 {M : ℕ} {r : ℝ} (hr : 0 ≤ r) {A : w427199 M K} (h : w779333 v r A) : v.ν A.trace ≤ r := by
  show v.ν (∑ i, A i i) ≤ r
  exact v660036 _ hr fun i _ => h i i

theorem w940295 {M : ℕ} (k : Fin M) : v080436 v 1 (Pi.single k (1 : K)) := by
  intro i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem w751016 {M : ℕ} {x : w295602 M K} (hx : x ≠ 0) (β : K) {B : ℝ} (h : ∀ σ, 0 ≤ σ → v080436 v σ x → v080436 v (B * σ) (β • x)) :
    v.ν β ≤ B := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hx (funext hc)
  have w713276 : (Finset.univ : Finset (Fin M)).Nonempty := ⟨p, Finset.mem_univ _⟩
  set σ := Finset.univ.sup' w713276 fun k => v.ν (x k)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' w713276 fun k => v.ν (x k)
  have hσ : v080436 v σ x := fun k => Finset.le_sup' (fun k => v.ν (x k)) (Finset.mem_univ k)
  have w205544 : 0 < σ := lt_of_lt_of_le (v.ν.pos hp) (hσ p)
  have := h σ w205544.le hσ q
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hq] at this
  exact le_of_mul_le_mul_right this w205544

end w785992

section w382098
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] (v : Val K)

theorem w261850 {s : ℝ} (hs : 0 ≤ s) {x : w295602 n K} (hx : v080436 v s x) : w779333 v s (ad L K x) := by
  intro i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact v660036 _ hs fun k _ => by
    rw [map_mul]
    exact (mul_le_mul (hx k) (w712016 v _) (v.ν.nonneg _) hs).trans (by rw [mul_one])

theorem w107870 : w825663 L K = (Int.castRingHom K).mapMatrix (Matrix.of fun i j => (L.c i * L.c j).trace) := by
  ext i j; simp [w825663]

theorem w014389 : v.ν (w825663 L K).det ≤ 1 := by
  rw [w107870, ← RingHom.map_det]; exact w712016 v _

theorem w605112 (i j : Fin n) : v.ν ((w825663 L K).adjugate i j) ≤ 1 := by
  rw [w107870, ← RingHom.map_adjugate]; exact w712016 v _

variable {c : ℕ} {b : ℝ}

theorem w482922 (h : v364617 L v c b) : 1 ≤ b ∧ 0 < v.ν (w825663 L K).det ∧ (v.ν (w825663 L K).det)⁻¹ ≤ b ∧
    ∀ m : ℕ, 0 < m → m ≤ 2 * c → (v.ν (m : K))⁻¹ ≤ b := by
  obtain ⟨-, h2⟩ := h
  rw [map_mul] at h2
  have hF := w051342 v (2 * c).factorial
  have hD := w014389 (L := L) v
  have hF0 := v.ν.nonneg ((2 * c).factorial : K)
  have hD0 := v.ν.nonneg (w825663 L K).det
  have hb : 0 ≤ b := by
    by_contra hb; push_neg at hb
    have : b * (v.ν ((2 * c).factorial : K) * v.ν (w825663 L K).det) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb.le (mul_nonneg hF0 hD0)
    linarith
  have w238492 : 0 < v.ν (w825663 L K).det := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, mul_zero] at h2; linarith
  refine ⟨?_, w238492, ?_, ?_⟩
  · nlinarith [mul_le_one₀ hF hD0 hD]
  · rw [inv_le_iff_one_le_mul₀ w238492]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 hF)) hD0]
  · intro m hm w171211
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm w171211
    have hmp : 0 < v.ν (m : K) := by
      have : v.ν ((2 * c).factorial : K) * v.ν (w825663 L K).det > 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have hF' : 0 < v.ν ((2 * c).factorial : K) := pos_of_mul_pos_left this hD0
      rw [hk, Nat.cast_mul, map_mul] at hF'
      exact pos_of_mul_pos_left hF' (v.ν.nonneg _)
    rw [hk, Nat.cast_mul, map_mul] at h2
    have w578897 := w051342 v k
    rw [inv_le_iff_one_le_mul₀ hmp]
    calc (1 : ℝ) ≤ b * (v.ν (m : K) * v.ν (k : K) * v.ν (w825663 L K).det) := h2
      _ ≤ b * (v.ν (m : K) * 1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply mul_le_mul (mul_le_mul_of_nonneg_left w578897 (v.ν.nonneg _)) hD hD0 (by positivity)
      _ = b * v.ν (m : K) := by ring

theorem w374364 (h : v364617 L v c b) {y : w295602 n K} {s : ℝ} (hs : 0 ≤ s) (hy : v080436 v s (w825663 L K *ᵥ y)) : v080436 v (b * s) y := by
  obtain ⟨hb, w238492, w826361, -⟩ := w482922 v h
  have h1 : (w825663 L K).det • y = (w825663 L K).adjugate *ᵥ (w825663 L K *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, w020488, one_mulVec]
  have h2 : v080436 v (1 * s) ((w825663 L K).adjugate *ᵥ (w825663 L K *ᵥ y)) :=
    w779333.v821038 (fun i j => w605112 v i j) hy zero_le_one hs
  intro l
  have := h2 l
  rw [← h1, one_mul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  have w352298 : v.ν (y l) ≤ s / v.ν (w825663 L K).det := by rw [le_div_iff₀ w238492]; linarith
  calc v.ν (y l) ≤ s / v.ν (w825663 L K).det := w352298
    _ = (v.ν (w825663 L K).det)⁻¹ * s := by ring
    _ ≤ b * s := mul_le_mul_of_nonneg_right w826361 hs

end w382098

section w566036
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {T : Submodule K (w295602 n K)} (R : w288919 L T) (v : Val K)

theorem w208606 {c : ℕ} {a : w295602 n K} (ha : a ∈ T) (hz : w873665 L c a) (j : Fin R.m) : ∃ k : ℤ, R.α j a = k := by
  by_contra hk
  push_neg at hk
  have w000881 : R.z j ∈ Module.End.eigenspace (ad L K a).mulVecLin (R.α j a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ((R.w648953 a ha).2 j).1]
  have w660186 : R.z j ∈ ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ := by
    have : R.z j ∈ (⊤ : Submodule K (w295602 n K)) := Submodule.mem_top
    rw [← hz] at this
    have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L a i) ≤
        ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ :=
      iSup₂_le fun k hk => le_iSup₂_of_le (f := fun μ (_ : μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c)) =>
        Module.End.eigenspace (ad L K a).mulVecLin μ) (k : K) ⟨k, hk, rfl⟩ le_rfl
    exact hle this
  have hnot : R.α j a ∉ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c) := by
    rintro ⟨k, -, hk'⟩; exact hk k hk'.symm
  have hd := (Module.End.eigenspaces_iSupIndep (ad L K a).mulVecLin).disjoint_biSup hnot
  have := Submodule.disjoint_def.1 hd _ w000881 w660186
  exact w449191 R j this

theorem w820014 {s : w295602 n K} (hs : s ∈ T) : ad L K s = ∑ j, R.α j s • R.π j := by
  refine w720728 fun y => ?_
  rw [w559441 R hs, Matrix.sum_mulVec]
  simp only [w020488]

theorem w294468 {c : ℕ} {b : ℝ} (ok : v364617 L v c b) (hπ : ∀ i, w779333 v b (R.π i)) {a : w295602 n K} (ha : a ∈ T)
    (hz : w873665 L c a) : v080436 v (b * b) a := by
  obtain ⟨hb, -⟩ := w482922 v ok
  refine w374364 v ok (by linarith) fun k => ?_
  have e1 : (w825663 L K *ᵥ a) k = Pi.single k 1 ⬝ᵥ w825663 L K *ᵥ a := by rw [single_dotProduct, one_mul]
  rw [e1, w581521.L.w891079, w820014 R ha, Finset.mul_sum, Matrix.trace_sum]
  refine v660036 _ (by linarith) fun j _ => ?_
  obtain ⟨m, hm⟩ := w208606 R ha hz j
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, map_mul, hm]
  have h1 := w715493 v (by linarith : (0 : ℝ) ≤ 1 * b)
    (w779333.mul (w261850 (L := L) v zero_le_one (w940295 v k)) (hπ j) zero_le_one (by linarith))
  calc v.ν (m : K) * v.ν (ad L K (Pi.single k 1) * R.π j).trace ≤ 1 * (1 * b) :=
        mul_le_mul (w712016 v m) h1 (v.ν.nonneg _) zero_le_one
    _ = b := by ring

end w566036

section w086940
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {K : Type} [Field K] [CharZero K]

def w593361 (L : w148367 n) (e : w427199 n K) (b : w295602 n K) : w295602 n K →ₗ[K] K where
  toFun a := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
  map_add' x y := by simp only [mulVec_add, w581521.L.w512220, add_mul, Matrix.trace_add]
  map_smul' c x := by
    simp only [mulVec_smul, w581521.L.w758509, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

theorem w790208 (e : w427199 n K) (a b : w295602 n K) :
    w593361 L e b a = (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := rfl

theorem w937456 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (a b : w295602 n K) :
    w593361 L e b a = w593361 L e a b := by
  have hA := w900903 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  rw [w790208, w790208, mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]

theorem w230284 {e : w427199 n K} (he : e * e = e) (a b : w295602 n K) : w593361 L e (e *ᵥ b) a = w593361 L e b a := by
  have h2 : e *ᵥ (e *ᵥ b) = e *ᵥ b := by rw [mulVec_mulVec, he]
  rw [w790208, w790208, h2]

theorem w778376 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (x y b : w295602 n K) : w593361 L e b (ad L K (e *ᵥ x) *ᵥ y) = -w593361 L e (ad L K (e *ᵥ x) *ᵥ b) y := by
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := w900903 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (w948028 hX z).symm
  rw [w790208, w790208, h2, h2, w581521.L.w343292, w581521.L.w343292]
  set X := ad L K (e *ᵥ x)
  set Y := ad L K (e *ᵥ y)
  set Z := ad L K (e *ᵥ b)
  have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
    rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [key]; ring

theorem w237125 {T : Submodule K (w295602 n K)} (R : w288919 L T) {e : w427199 n K} (he : e * e = e)
    (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    (∀ s ∈ T, w593361 L e s (R.z i) = 0) ∧ ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.w571971 i → w593361 L e (R.z j) (R.z i) = 0 := by
  have w682459 := w930729 R he w900903 hT hi
  have w009678 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.w648953 _ (w939428 R i)).2 i).1, w445955]
  have hinv := w778376 (L := L) he w900903
  have hs := w937456 (L := L) he w900903
  have h0 : ∀ a, w593361 L e 0 a = 0 := fun a => by rw [hs, map_zero]
  constructor
  · intro s hs'
    have h := hinv (R.c i) (R.z i) s
    rw [w682459, w009678, (R.w648953 _ (w939428 R i)).1 s hs', h0, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · intro j hj hj2
    obtain ⟨s, hs', w713276⟩ : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.w571971 i) fun s hs => by rw [((R.w648953 s hs).2 i).2]; linear_combination hc s hs)
    have w162504 := w327595 R hT hs'
    have h := hinv s (R.z i) (R.z j)
    rw [((R.w648953 _ w162504).2 i).1, ((R.w648953 _ w162504).2 j).1, w507259 R w900903 hT hi hs', w507259 R w900903 hT hj hs', map_smul,
      smul_eq_mul, ← hs (R.α j s • R.z j) (R.z i), map_smul, smul_eq_mul, hs (R.z j) (R.z i)] at h
    have h2 : (R.α i s + R.α j s) * w593361 L e (R.z j) (R.z i) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left w713276

theorem w047522 {T : Submodule K (w295602 n K)} (R : w288919 L T) (j : Fin R.m) (M : w427199 n K) :
    ∃ β : K, R.π j *ᵥ (M *ᵥ R.z j) = β • R.z j ∧ (R.π j * M).trace = β := by
  obtain ⟨p, hp⟩ : ∃ p, R.z j p ≠ 0 := by
    by_contra hc; push_neg at hc; exact w449191 R j (funext hc)
  obtain ⟨r, hrd⟩ : ∃ r : w295602 n K, r = fun q => R.π j p q / R.z j p := ⟨_, rfl⟩
  have hr : ∀ y, R.π j *ᵥ y = (r ⬝ᵥ y) • R.z j := by
    intro y
    obtain ⟨c, hc⟩ := w259038 R j y
    have hcp : c = (R.π j *ᵥ y) p / R.z j p := by
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hp, mul_one]
    rw [hc, hcp]
    congr 1
    simp only [hrd, dotProduct, mulVec, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hπ : R.π j = Matrix.vecMulVec (R.z j) r := by
    refine w720728 fun y => ?_
    rw [hr]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  refine ⟨r ⬝ᵥ (M *ᵥ R.z j), hr _, ?_⟩
  rw [hπ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem w534836 {T : Submodule K (w295602 n K)} (R : w288919 L T) {e : w427199 n K} (he : e * e = e)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) (y : w295602 n K) :
    R.π i *ᵥ (e *ᵥ y) = e *ᵥ (R.π i *ᵥ y) := by
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  have hpj : ∀ j, R.π i *ᵥ (e *ᵥ (R.π j *ᵥ y)) = if i = j then e *ᵥ (R.π j *ᵥ y) else 0 := by
    intro j
    obtain ⟨c, hc⟩ := w259038 R j y
    rw [hc, mulVec_smul, mulVec_smul]
    rcases w258246 R he hT j with h | h
    · rw [h, w550011]; split_ifs <;> simp
    · rw [h, mulVec_zero]; simp
  rw [hd, mulVec_add, w308164 R i (w327595 R hT (R.dec y).1), zero_add, mulVec_sum]
  simp_rw [hpj]
  simp

end w086940

section w806851
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (w295602 n K)}
  (R : w288919 L T) (v : Val K)

theorem w382491 {M : ℕ} {s s' : ℝ} {x : w295602 M K} (h : v080436 v s x) (hs : s ≤ s') : v080436 v s' x := fun i => (h i).trans hs

theorem w244427 {M : ℕ} {e' A : w427199 M K} (h : e'ᵀ * A = A * e') (u x : w295602 M K) :
    (e' *ᵥ u) ⬝ᵥ A *ᵥ x = u ⬝ᵥ A *ᵥ (e' *ᵥ x) := by
  rw [← vecMul_transpose e' u, ← dotProduct_mulVec, mulVec_mulVec, h, ← mulVec_mulVec]

theorem w412337 {c : ℕ} {b : ℝ} (w594483 : v364617 L' v c b) {u : w295602 n' K} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ k, v.ν (u ⬝ᵥ w825663 L' K *ᵥ Pi.single k 1) ≤ s) : v080436 v (b * s) u :=
  w374364 v w594483 hs fun k => by
    have e1 : (w825663 L' K *ᵥ u) k = u ⬝ᵥ w825663 L' K *ᵥ Pi.single k 1 := by
      rw [w581521.L.w198395, single_dotProduct, one_mul]
    rw [e1]; exact h k

theorem w307178 {c : ℕ} {b : ℝ} (w594483 : v364617 L' v c b) (hc : 2 * n ≤ c) {e : w427199 n K} {e' : w427199 n' K}
    {φ : Matrix (Fin n') (Fin n) K} (hp : v071449 L L' e e' φ) (w721173 : R.w812906 e) (w681963 : w779333 v b e') (hgd : R.w161820 v φ b) :
    R.w892023 v e φ (b ^ 6) := by
  obtain ⟨hb, -, -, hm⟩ := w482922 v w594483
  have w055743 : (0 : ℝ) ≤ b := by linarith
  have w917417 : (0 : ℝ) ≤ b * b := mul_nonneg w055743 w055743
  have hinj := w165161 hp
  obtain ⟨q, q', w190203, hq4, -, -, w985840⟩ := w961721 R hp w721173
  have hp' := hp
  obtain ⟨⟨he, -, w900903, -, -⟩, ⟨w772279, w747374, -, -, -⟩, hpe, hr, hpa⟩ := hp'
  obtain ⟨hT, w347418, -⟩ := w721173
  have hqb : (v.ν (q : K))⁻¹ ≤ b := hm q w190203 (by omega)
  have h2b : (v.ν (2 : K))⁻¹ ≤ b := by
    have := hm 2 (by norm_num) (by have := w594483.1; omega)
    simpa using this
  have hψ : ∀ w y, φ *ᵥ (ad L K (e *ᵥ w) *ᵥ y) = ad L' K (φ *ᵥ w) *ᵥ (φ *ᵥ y) := fun w y => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hκ : ∀ a w, v.ν ((φ *ᵥ a) ⬝ᵥ w825663 L' K *ᵥ (φ *ᵥ w)) ≤ b * v.ν (w593361 L e w a) := by
    intro a w
    have h := w985840 a w
    have w363424 : (q : K) ≠ 0 := by exact_mod_cast w190203.ne'
    have e1 : (φ *ᵥ a) ⬝ᵥ w825663 L' K *ᵥ (φ *ᵥ w) = (q' : K) * w593361 L e w a / q := by
      rw [eq_div_iff w363424, mul_comm, h, w790208]
    rw [e1, map_div₀, map_mul, div_eq_mul_inv]
    calc v.ν (q' : K) * v.ν (w593361 L e w a) * (v.ν (q : K))⁻¹ ≤ 1 * v.ν (w593361 L e w a) * b :=
          mul_le_mul (mul_le_mul_of_nonneg_right (w051342 v q') (v.ν.nonneg _)) hqb (inv_nonneg.2 (v.ν.nonneg _))
            (mul_nonneg zero_le_one (v.ν.nonneg _))
      _ = b * v.ν (w593361 L e w a) := by ring
  have hku : ∀ u, e' *ᵥ u = u → ∀ k, ∃ w, v080436 v b (φ *ᵥ w) ∧
      u ⬝ᵥ w825663 L' K *ᵥ Pi.single k 1 = u ⬝ᵥ w825663 L' K *ᵥ (φ *ᵥ w) := by
    intro u hu k
    have hmem : e' *ᵥ Pi.single k 1 ∈ LinearMap.range φ.mulVecLin := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hw' : φ *ᵥ w = e' *ᵥ Pi.single k 1 := hw
    refine ⟨w, ?_, ?_⟩
    · rw [hw']; exact w382491 v (w779333.v821038 w681963 (w940295 v k) w055743 zero_le_one) (by rw [mul_one])
    · rw [hw', ← w244427 w747374, hu]
  have w840286 : ∀ a, e' *ᵥ (φ *ᵥ a) = φ *ᵥ a := by
    intro a
    have : φ *ᵥ a ∈ LinearMap.range e'.mulVecLin := by rw [← hr]; exact ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := this
    have hy' : e' *ᵥ y = φ *ᵥ a := hy
    rw [← hy', mulVec_mulVec, w772279]
  have w291961 : ∀ j y s, 0 ≤ s → v080436 v s (φ *ᵥ y) → v080436 v (b * s) (φ *ᵥ (R.π j *ᵥ y)) := hgd
  refine ⟨?_, ?_⟩
  · intro i hi j k
    by_cases hx0 : v.ν ((φ *ᵥ R.z (R.w571971 i)) k) = 0
    · rw [hx0, mul_zero]; exact pow_nonneg w055743 6
    have hxp : 0 < v.ν ((φ *ᵥ R.z (R.w571971 i)) k) := lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hx0)
    have w682459 := w930729 R he w900903 hT hi
    have w009678 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.w648953 _ (w939428 R i)).2 i).1, w445955]
    obtain ⟨q0, w416487, -, -⟩ := w273447 (ad L K (R.c i) * ad L K (R.c i) * e) 4
      (w802622 _ (w301541 R he w900903 hT w347418 hi))
    have hcc : w593361 L e (R.c i) (R.c i) = q0 := by rw [w790208, w682459]; exact w416487
    have w286148 : (2 : K) * w593361 L e (R.z (R.w571971 i)) (R.z i) = q0 := by
      have h := w778376 (L := L) he w900903 (R.z i) (R.z (R.w571971 i)) (R.c i)
      have e0 : ad L K (R.z i) *ᵥ R.z (R.w571971 i) = R.c i := rfl
      have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by rw [w581521.L.w605519, w009678, neg_smul]
      rw [hi, e0, e1, w937456 he w900903 (R.z (R.w571971 i)) ((-2 : K) • R.z i), map_smul, smul_eq_mul] at h
      linear_combination -h + hcc
    have hX : v.ν (w593361 L e (R.z (R.w571971 i)) (R.z i)) ≤ b := by
      have w376289 : (2 : K) ≠ 0 := two_ne_zero
      have : w593361 L e (R.z (R.w571971 i)) (R.z i) = (q0 : K) / 2 := by rw [eq_div_iff w376289, mul_comm, w286148]
      rw [this, map_div₀, div_eq_mul_inv]
      calc v.ν (q0 : K) * (v.ν (2 : K))⁻¹ ≤ 1 * b := mul_le_mul (w051342 v q0) h2b (inv_nonneg.2 (v.ν.nonneg _)) zero_le_one
        _ = b := one_mul b
    have hl : ∀ l, v.ν ((φ *ᵥ R.z i) ⬝ᵥ w825663 L' K *ᵥ Pi.single l 1) ≤
        b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.w571971 i)) k)) := by
      intro l
      obtain ⟨w, hw, w503105⟩ := hku _ (w840286 _) l
      rw [w503105]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ w055743)
      obtain ⟨μ, hμ⟩ := w259038 R (R.w571971 i) (e *ᵥ w)
      have hsum : w593361 L e w (R.z i) = μ * w593361 L e (R.z (R.w571971 i)) (R.z i) := by
        rw [← w230284 he, w937456 he w900903 (R.z i) (e *ᵥ w)]
        have w590547 : e *ᵥ w = (e *ᵥ w - ∑ j, R.π j *ᵥ (e *ᵥ w)) + ∑ j, R.π j *ᵥ (e *ᵥ w) := by abel
        rw [w590547, map_add, map_sum, w937456 he w900903 _ (R.z i), (w237125 R he w900903 hT hi).1 _ (R.dec _).1, zero_add,
          Finset.sum_eq_single (R.w571971 i)]
        · rw [hμ, map_smul, smul_eq_mul, w937456 he w900903 (R.z (R.w571971 i)) (R.z i)]
        · intro j _ hj
          obtain ⟨w181974, w257032⟩ := w259038 R j (e *ᵥ w)
          rw [w257032, map_smul, smul_eq_mul, w937456 he w900903 (R.z j) (R.z i)]
          rcases w258246 R he hT j with hj' | hj'
          · rw [(w237125 R he w900903 hT hi).2 j hj' hj, mul_zero]
          · rw [w790208, hj', w581521.L.w611040]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, map_mul]
      have w611074 : v.ν μ * v.ν ((φ *ᵥ R.z (R.w571971 i)) k) ≤ b * b := by
        have hy2 : v080436 v b (φ *ᵥ (e *ᵥ w)) := by rw [mulVec_mulVec, hpe]; exact hw
        have := w291961 (R.w571971 i) (e *ᵥ w) b w055743 hy2 k
        rwa [hμ, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
      have hμ' : v.ν μ ≤ b * b / v.ν ((φ *ᵥ R.z (R.w571971 i)) k) := by rw [le_div_iff₀ hxp]; exact w611074
      calc v.ν μ * v.ν (w593361 L e (R.z (R.w571971 i)) (R.z i)) ≤ (b * b / v.ν ((φ *ᵥ R.z (R.w571971 i)) k)) * b :=
            mul_le_mul hμ' hX (v.ν.nonneg _) (div_nonneg w917417 hxp.le)
        _ = b * (b * b) / v.ν ((φ *ᵥ R.z (R.w571971 i)) k) := by ring
    have hu := w412337 v w594483 (mul_nonneg w055743 (div_nonneg (mul_nonneg w055743 w917417) hxp.le)) hl j
    calc v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.w571971 i)) k)
        ≤ b * (b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.w571971 i)) k))) * v.ν ((φ *ᵥ R.z (R.w571971 i)) k) :=
          mul_le_mul_of_nonneg_right hu hxp.le
      _ = b * (b * (b * (b * b))) * ((v.ν ((φ *ᵥ R.z (R.w571971 i)) k))⁻¹ * v.ν ((φ *ᵥ R.z (R.w571971 i)) k)) := by ring
      _ = b ^ 5 := by rw [inv_mul_cancel₀ hxp.ne']; ring
      _ ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
  · intro s hs r hr0 w468997
    have w162504 := w327595 R hT hs
    have w136790 : e *ᵥ (e *ᵥ s) = e *ᵥ s := by rw [mulVec_mulVec, he]
    have w877478 : 0 ≤ r * (b * b) := mul_nonneg hr0 w917417
    have hk : ∀ k, v.ν ((φ *ᵥ (e *ᵥ s)) ⬝ᵥ w825663 L' K *ᵥ Pi.single k 1) ≤ b * (r * (b * b)) := by
      intro k
      obtain ⟨w, hw, w503105⟩ := hku _ (w840286 _) k
      rw [w503105]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ w055743)
      rw [w790208, w136790, w820014 R w162504, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
      refine v660036 _ w877478 fun j _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, map_mul, Matrix.mul_assoc (R.π j)]
      obtain ⟨β, w195375, w117257⟩ := w047522 R j (ad L K (e *ᵥ w) * e)
      rw [w117257]
      rcases w258246 R he hT j with hj | hj
      · rw [w507259 R w900903 hT hj hs]
        refine mul_le_mul (w468997 j hj) ?_ (v.ν.nonneg _) hr0
        refine w751016 v (fun h0 => w449191 R j (hinj _ hj h0)) β fun σ hσ hx => ?_
        rw [← mulVec_mulVec, hj] at w195375
        have e2 : β • (φ *ᵥ R.z j) = φ *ᵥ (R.π j *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [w195375, mulVec_smul]
        rw [e2]
        have h3 : v080436 v (b * σ) (φ *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hψ]; exact w779333.v821038 (w261850 v w055743 hw) hx w055743 hσ
        exact w382491 v (w291961 j _ _ (mul_nonneg w055743 hσ) h3) (le_of_eq (by ring))
      · have w814361 : β = 0 := by
          rw [← mulVec_mulVec, hj, mulVec_zero, mulVec_zero] at w195375
          exact (smul_eq_zero.1 w195375.symm).resolve_right (w449191 R j)
        rw [w814361, map_zero, mul_zero]; exact w877478
    intro k'
    refine ((w412337 v w594483 (mul_nonneg w055743 w877478) hk) k').trans ?_
    calc b * (b * (r * (b * b))) = b ^ 4 * r := by ring
      _ ≤ b ^ 6 * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by norm_num)) hr0

end w806851

theorem w497254 : w641763 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, w594483⟩, ⟨hps, w721173, -⟩, ⟨hbe, w729057, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := w721173
  obtain ⟨hT, -, -⟩ := hsl'
  have w422160 := hps
  obtain ⟨w387345, -, -, -, -⟩ := w422160
  have w480449 := w387345
  obtain ⟨he, -, w900903, -, -⟩ := w480449
  obtain ⟨hb, -⟩ := w482922 v ok
  have w055743 : (0 : ℝ) ≤ b := by linarith
  refine ⟨w307178 R v w594483 (by omega) hps w721173 w729057 hgd,
    w307178 R v ok (by omega) ⟨w387345, w387345, he, rfl, fun a => ?_⟩ w721173 hbe ?_, ?_⟩
  · exact (w900903 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show v080436 v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← w534836 R he hT j y]
    exact w779333.v821038 (hπ j) hy w055743 hs
  · intro a ha hz
    exact w382491 v (w294468 R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])

end w581521.w608183
