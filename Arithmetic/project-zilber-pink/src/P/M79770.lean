import Mathlib
import P.M55511

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix

section w931113
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {T : Submodule K (w295602 n K)} (R : w288919 L T)

theorem w308164 (k : Fin R.m) {s : w295602 n K} (hs : s ∈ T) : R.π k *ᵥ s = 0 := (R.w314679 k).2.2.2 s hs

theorem w550011 (k j : Fin R.m) : R.π k *ᵥ R.z j = if k = j then R.z j else 0 := by
  split_ifs with h
  · subst h; exact (R.w314679 k).2.1
  · exact (R.w314679 j).2.2.1 k h

theorem w259038 (k : Fin R.m) (y : w295602 n K) : ∃ c : K, R.π k *ᵥ y = c • R.z k := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
  exact ⟨c, hc.symm⟩

theorem w807976 (k j : Fin R.m) (y : w295602 n K) :
    R.π k *ᵥ (R.π j *ᵥ y) = if k = j then R.π j *ᵥ y else 0 := by
  obtain ⟨c, hc⟩ := w259038 R j y
  rw [hc, mulVec_smul, w550011]
  split_ifs <;> simp

theorem w117699 (y : w295602 n K) : y ∈ T ↔ ∀ k, R.π k *ᵥ y = 0 := by
  constructor
  · intro hy k; exact w308164 R k hy
  · intro h
    have := (R.dec y).1
    simpa [h] using this

theorem w559441 {s : w295602 n K} (hs : s ∈ T) (y : w295602 n K) :
    ad L K s *ᵥ y = ∑ j, R.α j s • (R.π j *ᵥ y) := by
  have ht := (R.dec y).1
  have e1 : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  conv_lhs => rw [e1]
  rw [mulVec_add, (R.w648953 s hs).1 _ ht, zero_add, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := w259038 R j y
  rw [hc, mulVec_smul, ((R.w648953 s hs).2 j).1, smul_comm]

theorem w551657 {s : w295602 n K} (hs : s ∈ T) (k : Fin R.m) (y : w295602 n K) :
    R.π k *ᵥ (ad L K s *ᵥ y) = R.α k s • (R.π k *ᵥ y) := by
  rw [w559441 R hs, mulVec_sum]
  simp_rw [mulVec_smul, w807976]
  simp

theorem w939428 (i : Fin R.m) : R.c i ∈ T := (R.co i).1
theorem w045045 (i j : Fin R.m) : R.α j (R.c i) = (R.A i j : K) := ((R.co i).2.2 j).1
theorem w449191 (i : Fin R.m) : R.z i ≠ 0 := (R.w314679 i).1

theorem w445955 [CharZero K] (i : Fin R.m) : R.α i (R.c i) = 2 := by
  rw [w045045, (R.co i).2.1]; norm_num

theorem w662698 [CharZero K] (i : Fin R.m) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨R.c i, w939428 R i, by rw [w445955]; norm_num⟩

theorem w261973 (i j : Fin R.m) (h : i ≠ j) : ∃ s ∈ T, R.α i s ≠ R.α j s := by
  by_contra hc
  push_neg at hc
  exact h (R.inj i j hc)

theorem w750254 [CharZero K] (i : Fin R.m) {y : w295602 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = R.α i s • y) :
    ∃ c : K, y = c • R.z i := by
  have hk : ∀ k, k ≠ i → R.π k *ᵥ y = 0 := by
    intro k hk
    obtain ⟨s, hs, w713276⟩ := w261973 R k i hk
    have h1 := w551657 R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (R.α i s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm w713276
    · exact h
  obtain ⟨c, hc⟩ := w259038 R i y
  refine ⟨c, ?_⟩
  obtain ⟨s, hs, w713276⟩ := w662698 R i
  have e1 := hy s hs
  have e2 : ad L K s *ᵥ y = R.α i s • (R.π i *ᵥ y) := by
    rw [w559441 R hs, Finset.sum_eq_single i (fun k _ hki => by rw [hk k hki, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
  have : R.α i s • (y - R.π i *ᵥ y) = 0 := by rw [smul_sub, ← e1, ← e2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact absurd h w713276
  · rw [← hc]; exact sub_eq_zero.1 h

theorem w719435 (i : Fin R.m) : R.w571971 (R.w571971 i) = i :=
  R.inj _ _ fun s hs => by rw [((R.w648953 s hs).2 (R.w571971 i)).2, ((R.w648953 s hs).2 i).2, neg_neg]

theorem w215445 [CharZero K] (i : Fin R.m) : R.w571971 i ≠ i := by
  intro h
  obtain ⟨s, hs, w713276⟩ := w662698 R i
  have := ((R.w648953 s hs).2 i).2
  rw [h] at this
  exact w713276 (by linear_combination this / 2)

end w931113

section w236315
variable {K : Type} [Field K] {N : ℕ}

theorem w020488 {M : ℕ} (c : K) (A : w427199 M K) (x : w295602 M K) : (c • A) *ᵥ x = c • (A *ᵥ x) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem w720728 {M : ℕ} {A B : w427199 M K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem w167995 {M M' : ℕ} {A B : Matrix (Fin M') (Fin M) K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem w948028 {M : ℕ} {A e : w427199 M K} (h : A * e = e * A) (y : w295602 M K) : A *ᵥ (e *ᵥ y) = e *ᵥ (A *ᵥ y) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]

theorem w259175 [CharZero K] {H E F : w427199 N K} (hef : E * F - F * E = H) (w805536 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : w295602 N K} (w573381 : H *ᵥ v = 0) (h1 : E *ᵥ (E *ᵥ v) = 0)
    (h2 : F *ᵥ (F *ᵥ v) = 0) (h3 : F *ᵥ (F *ᵥ (E *ᵥ v)) = 0) : E *ᵥ v = 0 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) w805536
    simp only [sub_mulVec, ← mulVec_mulVec, w020488] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, w020488] at this
    exact sub_eq_iff_eq_add'.1 this
  have hu : H *ᵥ (F *ᵥ v) = (-2 : K) • (F *ᵥ v) := by rw [C, w573381, mulVec_zero, zero_add]
  have w168374 : F *ᵥ (E *ᵥ v) = E *ᵥ (F *ᵥ v) := by rw [A v, w573381, add_zero]
  have A' := A (F *ᵥ v)
  rw [h2, mulVec_zero, hu] at A'
  have w290988 : F *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ v) := by
    rw [w168374, eq_sub_of_add_eq A'.symm]; simp
  have hu0 : F *ᵥ v = 0 := by
    rw [h3] at w290988
    exact (smul_eq_zero.1 w290988.symm).resolve_left two_ne_zero
  have w492373 : F *ᵥ (E *ᵥ v) = 0 := by rw [w168374, hu0, mulVec_zero]
  have w169195 : H *ᵥ (E *ᵥ v) = (2 : K) • (E *ᵥ v) := by rw [B, w573381, mulVec_zero, zero_add]
  have A2 := A (E *ᵥ v)
  rw [w492373, mulVec_zero, h1, mulVec_zero, zero_add, w169195] at A2
  exact (smul_eq_zero.1 A2.symm).resolve_left two_ne_zero

end w236315


section w092566
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {T : Submodule K (w295602 n K)} (R : w288919 L T)

include R in
theorem w327595 {e : w427199 n K} (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {s : w295602 n K} (hs : s ∈ T) :
    e *ᵥ s ∈ T := by
  rw [w117699 R]
  intro k
  have h0 : ad L K (R.c k) *ᵥ (e *ᵥ s) = 0 := by
    rw [w948028 (hT _ (w939428 R k)), (R.w648953 _ (w939428 R k)).1 s hs, mulVec_zero]
  have := w551657 R (w939428 R k) k (e *ᵥ s)
  rw [h0, mulVec_zero, w445955] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

theorem w258246 {e : w427199 n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) :
    e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0 := by
  obtain ⟨c, hc⟩ := w750254 R i (y := e *ᵥ R.z i) fun s hs => by
    rw [w948028 (hT s hs), ((R.w648953 s hs).2 i).1, mulVec_smul]
  have h2 : e *ᵥ (e *ᵥ R.z i) = e *ᵥ R.z i := by rw [mulVec_mulVec, he]
  rw [hc, mulVec_smul, hc, smul_smul] at h2
  have : (c * c - c) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · have : c * (c - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h1
    · right; rw [hc, h0, zero_smul]
    · left; rw [hc, sub_eq_zero.1 h1, one_smul]
  · exact absurd h (w449191 R i)

theorem w507259 {e : w427199 n K} (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) {s : w295602 n K} (hs : s ∈ T) :
    R.α i (e *ᵥ s) = R.α i s := by
  have w162504 := w327595 R hT hs
  have h1 : ad L K (e *ᵥ s) *ᵥ R.z i = R.α i s • R.z i := by
    rw [w581521.L.w605519 (L := L) (e *ᵥ s) (R.z i), w948028 (w900903 _ hi) s, w581521.L.w605519 (L := L) (R.z i) s,
      ((R.w648953 s hs).2 i).1, mulVec_neg, neg_neg, mulVec_smul, hi]
  have h2 := ((R.w648953 _ w162504).2 i).1
  rw [h1] at h2
  have : (R.α i s - R.α i (e *ᵥ s)) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (w449191 R i)

theorem w407094 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.z (R.w571971 i) = R.z (R.w571971 i) := by
  rcases w258246 R he hT (R.w571971 i) with h | h
  · exact h
  · exfalso
    have h0 : e *ᵥ R.c i = 0 := by
      show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.w571971 i)) = 0
      rw [← w948028 (w900903 _ hi), h, mulVec_zero]
    have := w507259 R w900903 hT hi (w939428 R i)
    rw [h0, map_zero, w445955] at this
    exact two_ne_zero this.symm

theorem w930729 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.c i = R.c i := by
  show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.w571971 i)) = ad L K (R.z i) *ᵥ R.z (R.w571971 i)
  rw [← w948028 (w900903 _ hi), w407094 R he w900903 hT hi]

theorem w837544 {β : w295602 n K → K} {y : w295602 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = β s • y) {s₀ : w295602 n K}
    (hs₀ : s₀ ∈ T) (hb : β s₀ ≠ 0) :
    y = ∑ k, R.π k *ᵥ y ∧ ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
  have hk : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
    intro k hk s hs
    have h1 := w551657 R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (β s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hk
  refine ⟨?_, hk⟩
  have e1 := hy s₀ hs₀
  rw [w559441 R hs₀] at e1
  have e2 : ∑ j, R.α j s₀ • (R.π j *ᵥ y) = β s₀ • ∑ j, R.π j *ᵥ y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R.π j *ᵥ y = 0
    · rw [h, smul_zero, smul_zero]
    · rw [hk j h s₀ hs₀]
  rw [e2] at e1
  have : β s₀ • (y - ∑ j, R.π j *ᵥ y) = 0 := by rw [smul_sub, e1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hb)

theorem w180977 (i : Fin R.m) :
    ad L K (R.z i) * ad L K (R.z (R.w571971 i)) - ad L K (R.z (R.w571971 i)) * ad L K (R.z i) = ad L K (R.c i) ∧
    ad L K (R.c i) * ad L K (R.z i) - ad L K (R.z i) * ad L K (R.c i) = (2 : K) • ad L K (R.z i) ∧
    ad L K (R.c i) * ad L K (R.z (R.w571971 i)) - ad L K (R.z (R.w571971 i)) * ad L K (R.c i) = (-2 : K) • ad L K (R.z (R.w571971 i)) := by
  refine ⟨(w581521.L.w343292 _ _).symm, ?_, ?_⟩
  · rw [← w581521.L.w343292, ((R.w648953 _ (w939428 R i)).2 i).1, w445955, w581521.L.w758509]
  · rw [← w581521.L.w343292, ((R.w648953 _ (w939428 R i)).2 (R.w571971 i)).1, ((R.w648953 _ (w939428 R i)).2 i).2, w445955, w581521.L.w758509]
    all_goals norm_num

theorem w003998 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (w721173 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.w571971 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    (i : Fin R.m) (h : ∀ s ∈ T, R.α i (e *ᵥ s) = 0) : ad L K (R.z i) * e = 0 := by
  have hi : e *ᵥ R.z i = 0 := by
    rcases w258246 R he hT i with h1 | h1
    · have := w507259 R w900903 hT h1 (w939428 R i)
      rw [h (R.c i) (w939428 R i), w445955] at this
      exact absurd this.symm two_ne_zero
    · exact h1
  have hz : ∀ j, e *ᵥ R.z j = R.z j → ad L K (R.z i) *ᵥ R.z j = 0 := by
    intro j hj
    have hng := w407094 R he w900903 hT hj
    have hij : i ≠ j := fun h' => w449191 R i (by rw [← h'] at hj; rw [← hj, hi])
    have hinj : i ≠ R.w571971 j := fun h' => w449191 R i (by rw [← h'] at hng; rw [← hng, hi])
    have hcj : R.α i (R.c j) = 0 := by rw [← w930729 R he w900903 hT hj]; exact h _ (w939428 R j)
    obtain ⟨t1, t2, w823203⟩ := w180977 R j
    have w573381 : ad L K (R.c j) *ᵥ R.z i = 0 := by rw [((R.w648953 _ (w939428 R j)).2 i).1, hcj, zero_smul]
    have h1 : ad L K (R.z j) *ᵥ (ad L K (R.z j) *ᵥ R.z i) = 0 := w721173 j i hj hij hinj
    have h2 : ad L K (R.z (R.w571971 j)) *ᵥ (ad L K (R.z (R.w571971 j)) *ᵥ R.z i) = 0 :=
      w721173 (R.w571971 j) i hng hinj (by rw [w719435]; exact hij)
    set w := ad L K (R.z j) *ᵥ R.z i with hw
    have hwt : ∀ s ∈ T, ad L K s *ᵥ w = (R.α i s + R.α j s) • w := by
      intro s hs
      rw [hw, w581521.L.v511422, ((R.w648953 s hs).2 j).1, w581521.L.w758509, w020488, ((R.w648953 s hs).2 i).1, mulVec_smul,
        add_smul]
      abel
    have h3 : ad L K (R.z (R.w571971 j)) *ᵥ (ad L K (R.z (R.w571971 j)) *ᵥ w) = 0 := by
      have hb : R.α i (R.c j) + R.α j (R.c j) ≠ 0 := by rw [hcj, w445955]; norm_num
      obtain ⟨d1, d2⟩ := w837544 R hwt (w939428 R j) hb
      rw [d1, mulVec_sum, mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : R.π k *ᵥ w = 0
      · rw [hk, mulVec_zero, mulVec_zero]
      · have hak := d2 k hk
        obtain ⟨c, hc⟩ := w259038 R k w
        have hkj : k ≠ R.w571971 j := by
          intro h'
          have := hak _ (w939428 R j)
          rw [h', ((R.w648953 _ (w939428 R j)).2 j).2, hcj, w445955] at this
          norm_num at this
        have hkj' : k ≠ R.w571971 (R.w571971 j) := by
          rw [w719435]
          intro h'
          obtain ⟨s, hs, w713276⟩ := w662698 R i
          have := hak s hs
          rw [h'] at this
          exact w713276 (by linear_combination -this)
        rw [hc, mulVec_smul, mulVec_smul, w721173 (R.w571971 j) k hng hkj hkj', smul_zero]
    rw [w581521.L.w605519 (L := L) (R.z i) (R.z j), w259175 t1 t2 w823203 w573381 h1 h2 h3, neg_zero]
  refine w720728 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  rw [hd, mulVec_add, mulVec_sum]
  have ht : ad L K (R.z i) *ᵥ (e *ᵥ (y - ∑ j, R.π j *ᵥ y)) = 0 := by
    have hT' := w327595 R hT (R.dec y).1
    rw [w581521.L.w605519, ((R.w648953 _ hT').2 i).1, h _ (R.dec y).1, zero_smul, neg_zero]
  rw [ht, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := w259038 R j y
  rw [hc, mulVec_smul, mulVec_smul]
  rcases w258246 R he hT j with hj | hj
  · rw [hj, hz j hj, smul_zero]
  · rw [hj, mulVec_zero, smul_zero]

end w092566

section w799941
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem w485159 {H : w427199 N K} (a : K) (w : ℕ → w295602 N K) (hw : ∀ j, w j ≠ 0) (hH : ∀ j : ℕ, H *ᵥ w j = (a + 2 * j) • w j) :
    False := by
  have hli : LinearIndependent K w := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' H) (fun j : ℕ => a + 2 * j) ?_ w fun j => ?_
    · intro i j hij
      have : (2 : K) * i = 2 * j := by simpa using hij
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hH]), hw j⟩
  have := hli.finite
  exact not_finite ℕ

theorem w986444 {H E F : w427199 N K} (hef : E * F - F * E = H) (w805536 : H * E - E * H = (2 : K) • E)
    {u : w295602 N K} (hu : u ≠ 0) (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0)
    (hl : ∀ j : ℕ, ((j : K) + 1) * (lam + j) ≠ 0) : False := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) w805536
    simp only [sub_mulVec, ← mulVec_mulVec, w020488] at this
    exact sub_eq_iff_eq_add'.1 this
  let w : ℕ → w295602 N K := fun j => (E ^ j) *ᵥ u
  have w623820 : ∀ j, w (j + 1) = E *ᵥ w j := fun j => by
    simp only [w]; rw [pow_succ', ← mulVec_mulVec]
  have w169195 : ∀ j : ℕ, H *ᵥ w j = (lam + 2 * j) • w j := by
    intro j
    induction j with
    | zero => simpa [w] using hH
    | succ j ih =>
      rw [w623820, B, ih, mulVec_smul, ← add_smul]
      congr 1; push_cast; ring
  have w168374 : ∀ j : ℕ, F *ᵥ w (j + 1) = (-(((j : K) + 1) * (lam + j))) • w j := by
    intro j
    induction j with
    | zero =>
      rw [w623820]
      have := A (w 0)
      simp only [w, pow_zero, one_mulVec] at this ⊢
      rw [hF, mulVec_zero] at this
      rw [hH] at this
      have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
      rw [h2]; simp
    | succ j ih =>
      rw [w623820 (j + 1)]
      have := A (w (j + 1))
      rw [ih, mulVec_smul, ← w623820 j, w169195] at this
      have h2 : F *ᵥ (E *ᵥ w (j + 1)) = (-(((j : K) + 1) * (lam + j))) • w (j + 1) - (lam + 2 * ((j + 1 : ℕ) : K)) • w (j + 1) := by
        rw [this]; abel
      rw [h2, ← sub_smul]
      congr 1
      push_cast; ring
  have hnz : ∀ j, w j ≠ 0 := by
    intro j
    induction j with
    | zero => simpa [w] using hu
    | succ j ih =>
      intro h0
      have := w168374 j
      rw [h0, mulVec_zero] at this
      exact ih ((smul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (hl j)))
  exact w485159 lam w hnz w169195

theorem w271284 {H E F : w427199 N K} (hef : E * F - F * E = H) (w805536 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : w295602 N K} (w961853 : v ≠ 0) (m : ℤ) (w573381 : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : m ≤ 1 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) w805536
    simp only [sub_mulVec, ← mulVec_mulVec, w020488] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, w020488] at this
    exact sub_eq_iff_eq_add'.1 this
  by_contra hm
  push_neg at hm
  have w605702 : ∀ (k : ℤ), 1 ≤ k → ∀ j : ℕ, ((j : K) + 1) * ((k : K) + j) ≠ 0 := by
    intro k hk j
    have e1 : ((j : K) + 1) * ((k : K) + j) = (((j + 1 : ℤ) * (k + j) : ℤ) : K) := by push_cast; ring
    rw [e1, Int.cast_ne_zero]
    have : (0 : ℤ) < (j + 1) * (k + j) := by apply mul_pos <;> omega
    exact this.ne'
  have w774246 : H *ᵥ (F *ᵥ v) = ((m - 2 : ℤ) : K) • (F *ᵥ v) := by
    rw [C, w573381, mulVec_smul, ← add_smul]; congr 1; push_cast; ring
  by_cases hu : F *ᵥ v = 0
  · exact w986444 hef w805536 w961853 (m : K) w573381 hu (w605702 m (by omega))
  by_cases w078760 : 3 ≤ m
  · exact w986444 hef w805536 hu _ w774246 h2 (w605702 (m - 2) (by omega))
  have w304552 : m = 2 := by omega
  subst w304552
  have w120801 : H *ᵥ (F *ᵥ v) = 0 := by rw [w774246]; all_goals norm_num
  have w084967 : F *ᵥ (E *ᵥ (F *ᵥ v)) = 0 := by
    have := A (F *ᵥ v)
    rw [h2, mulVec_zero, w120801, add_zero] at this
    exact this.symm
  have w183501 : H *ᵥ (E *ᵥ (F *ᵥ v)) = ((2 : ℤ) : K) • (E *ᵥ (F *ᵥ v)) := by
    rw [B, w120801, mulVec_zero, zero_add]; all_goals norm_num
  have w904687 : E *ᵥ (F *ᵥ v) = 0 := by
    by_contra w713276
    exact w986444 hef w805536 w713276 _ w183501 w084967 (w605702 2 (by norm_num))
  have w168374 : F *ᵥ (E *ᵥ v) = (-2 : K) • v := by
    have := A v
    rw [w904687, w573381] at this
    have h' : F *ᵥ (E *ᵥ v) = -(((2 : ℤ) : K) • v) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h']; all_goals norm_num
  have w169195 : H *ᵥ (E *ᵥ v) = (4 : K) • (E *ᵥ v) := by
    rw [B, w573381, mulVec_smul, ← add_smul]; all_goals norm_num
  have w312923 : E *ᵥ (F *ᵥ (E *ᵥ v)) = (4 : K) • (E *ᵥ v) := by rw [A, h1, mulVec_zero, zero_add, w169195]
  have w866820 : H *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [C, w169195, mulVec_smul, ← add_smul]; all_goals norm_num
  have w246848 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = (6 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [A, w312923, mulVec_smul, w866820, ← add_smul]; all_goals norm_num
  have h0 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = 0 := by
    rw [w168374, mulVec_smul, mulVec_smul, w904687, smul_zero]
  rw [h0, w168374, smul_smul] at w246848
  have := (smul_eq_zero.1 w246848.symm).resolve_right w961853
  norm_num at this

theorem w374704 {H E F : w427199 N K} (hef : E * F - F * E = H) (w805536 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : w295602 N K} (w961853 : v ≠ 0) (m : ℤ) (w573381 : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : |m| ≤ 1 := by
  have a1 := w271284 hef w805536 hhf w961853 m w573381 h1 h2
  have a2 := w271284 (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, w805536, neg_smul])
    w961853 (-m) (by rw [neg_mulVec, w573381]; push_cast; rw [neg_smul]) h2 h1
  rw [abs_le]; constructor <;> omega

end w799941

section w688053
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {T : Submodule K (w295602 n K)} (R : w288919 L T)

theorem w980451 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (w721173 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.w571971 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) (h1 : j ≠ i) (h2 : j ≠ R.w571971 i) : |R.A i j| ≤ 1 := by
  obtain ⟨t1, t2, w823203⟩ := w180977 R i
  have hng := w407094 R he w900903 hT hi
  refine w374704 t1 t2 w823203 (w449191 R j) (R.A i j) ?_ (w721173 i j hi h1 h2) (w721173 (R.w571971 i) j hng ?_ ?_)
  · rw [((R.w648953 _ (w939428 R i)).2 j).1, w045045]
  · exact h2
  · rw [w719435]; exact h1

theorem w852610 (i : Fin R.m) : R.A i (R.w571971 i) = -2 := by
  have h := w045045 R i (R.w571971 i)
  rw [((R.w648953 _ (w939428 R i)).2 i).2, w445955] at h
  exact_mod_cast h.symm

theorem w346566 (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1

theorem w568238 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (w721173 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.w571971 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) : w873665 L 2 (R.c i) := by
  have hA : ∀ j, R.A i j ∈ Set.Icc (-(2 : ℕ) : ℤ) (2 : ℕ) := by
    intro j
    by_cases h1 : j = i
    · subst h1; rw [w346566]; norm_num
    by_cases h2 : j = R.w571971 i
    · subst h2; rw [w852610]; norm_num
    have := w980451 R he w900903 hT w721173 hi j h1 h2
    rw [abs_le] at this
    constructor <;> push_cast <;> omega
  rw [w873665, eq_top_iff]
  intro y _
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
  · refine Submodule.mem_iSup_of_mem (0 : ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, (R.w648953 _ (w939428 R i)).1 _ (R.dec y).1]
    simp
  · refine Submodule.mem_iSup_of_mem (R.A i j) (Submodule.mem_iSup_of_mem (hA j) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    obtain ⟨c, hc⟩ := w259038 R j y
    rw [hc, mulVec_smul, ((R.w648953 _ (w939428 R i)).2 j).1, w045045, smul_comm]

end w688053

section w311010
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {K : Type} [Field K] [CharZero K]

theorem w165161 {e : w427199 n K} {e' : w427199 n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : v071449 L L' e e' ψ) :
    ∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0 := by
  obtain ⟨⟨he, -, w900903, -, w817391⟩, ⟨-, -, -, ⟨a', ha'⟩, -⟩, hpe, hr, hpa⟩ := hp
  let V : Submodule K (w295602 n K) := LinearMap.ker ψ.mulVecLin ⊓ LinearMap.range e.mulVecLin
  have hV : V ≤ LinearMap.range e.mulVecLin := inf_le_right
  have hinv : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hy1, ⟨y', hy'⟩⟩ := hy
    have w367058 : ψ *ᵥ y = 0 := hy1
    have w417329 : e *ᵥ y' = y := hy'
    have w284325 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine ⟨?_, ⟨ad L K (e *ᵥ a) *ᵥ y', ?_⟩⟩
    · show ψ *ᵥ (ad L K (e *ᵥ a) *ᵥ y) = 0
      rw [mulVec_mulVec, hpa, ← mulVec_mulVec, w367058, mulVec_zero]
    · show e *ᵥ (ad L K (e *ᵥ a) *ᵥ y') = ad L K (e *ᵥ a) *ᵥ y
      rw [← w948028 (w900903 _ w284325), w417329]
  rcases w817391 V hV hinv with h0 | h1
  · intro a ha w688400
    have : a ∈ V := ⟨w688400, ⟨a, ha⟩⟩
    rw [h0] at this
    exact (Submodule.mem_bot K).1 this
  · exfalso
    have hψ : ψ = 0 := by
      refine w167995 fun y => ?_
      have : e *ᵥ y ∈ V := by rw [h1]; exact ⟨y, rfl⟩
      have h2 : ψ *ᵥ (e *ᵥ y) = 0 := this.1
      rw [← hpe, ← mulVec_mulVec, h2, zero_mulVec]
    have w681963 : e' = 0 := by
      refine w167995 fun y => ?_
      have : e' *ᵥ y ∈ LinearMap.range e'.mulVecLin := ⟨y, rfl⟩
      rw [← hr, hψ] at this
      obtain ⟨x, hx⟩ := this
      have hx' : (0 : Matrix (Fin n') (Fin n) K) *ᵥ x = e' *ᵥ y := hx
      rw [zero_mulVec] at hx'
      rw [← hx', zero_mulVec]
    apply ha'
    rw [w681963, zero_mulVec, w581521.L.w611040, zero_mul]

end w311010

section w337784
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem w918266 {H E : w427199 N K} (w805536 : H * E - E * H = (2 : K) • E) {v : w295602 N K} {μ : K} (w573381 : H *ᵥ v = μ • v) :
    ∀ j : ℕ, H *ᵥ ((E ^ j) *ᵥ v) = (μ + 2 * j) • ((E ^ j) *ᵥ v) := by
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) w805536
    simp only [sub_mulVec, ← mulVec_mulVec, w020488] at this
    exact sub_eq_iff_eq_add'.1 this
  intro j
  induction j with
  | zero => simpa using w573381
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, B, ih, mulVec_smul, ← add_smul]
    congr 1; push_cast; ring

theorem w183715 {H E F : w427199 N K} (hef : E * F - F * E = H) (w805536 : H * E - E * H = (2 : K) • E)
    {u : w295602 N K} (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0) :
    ∀ j : ℕ, F *ᵥ ((E ^ (j + 1)) *ᵥ u) = (-(((j : K) + 1) * (lam + j))) • ((E ^ j) *ᵥ u) := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have w169195 := w918266 w805536 hH
  have w623820 : ∀ j : ℕ, (E ^ (j + 1)) *ᵥ u = E *ᵥ ((E ^ j) *ᵥ u) := fun j => by rw [pow_succ', ← mulVec_mulVec]
  intro j
  induction j with
  | zero =>
    rw [w623820]
    have := A u
    simp only [pow_zero, one_mulVec] at this ⊢
    rw [hF, mulVec_zero, hH] at this
    have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h2]; simp
  | succ j ih =>
    rw [w623820 (j + 1)]
    have := A ((E ^ (j + 1)) *ᵥ u)
    rw [ih, mulVec_smul, ← w623820 j, w169195] at this
    have h2 : F *ᵥ (E *ᵥ ((E ^ (j + 1)) *ᵥ u)) = (-(((j : K) + 1) * (lam + j))) • ((E ^ (j + 1)) *ᵥ u) -
        (lam + 2 * ((j + 1 : ℕ) : K)) • ((E ^ (j + 1)) *ᵥ u) := by
      rw [this]; abel
    rw [h2, ← sub_smul]
    congr 1
    push_cast; ring

theorem w224589 {H E : w427199 N K} (w805536 : H * E - E * H = (2 : K) • E) {v : w295602 N K} (w961853 : v ≠ 0) (μ : K)
    (w573381 : H *ᵥ v = μ • v) : ∃ k : ℕ, (E ^ k) *ᵥ v ≠ 0 ∧ E *ᵥ ((E ^ k) *ᵥ v) = 0 := by
  classical
  have hex : ∃ j, (E ^ j) *ᵥ v = 0 := by
    by_contra h
    push_neg at h
    exact w485159 μ (fun j => (E ^ j) *ᵥ v) h (w918266 w805536 w573381)
  have hj0 : (E ^ Nat.find hex) *ᵥ v = 0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mulVec] at hj0
    exact w961853 hj0
  refine ⟨Nat.find hex - 1, Nat.find_min hex (by omega), ?_⟩
  rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact hj0

theorem w445328 {H E F : w427199 N K} (hef : E * F - F * E = H) (w805536 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : w295602 N K} (w961853 : v ≠ 0) (μ : K) (w573381 : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ k + 1 ≤ N := by
  obtain ⟨k, w532320, w578897⟩ := w224589 w805536 w961853 μ w573381
  have w169195 : H *ᵥ ((E ^ k) *ᵥ v) = (μ + 2 * k) • ((E ^ k) *ᵥ v) := w918266 w805536 w573381 k
  have w660541 : F * E - E * F = -H := by rw [← hef]; abel
  have w720082 : (-H) * F - F * (-H) = (2 : K) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg]
  have w169816 : (-H) *ᵥ ((E ^ k) *ᵥ v) = (-(μ + 2 * k)) • ((E ^ k) *ᵥ v) := by rw [neg_mulVec, w169195, neg_smul]
  have c2 := w183715 w660541 w720082 (-(μ + 2 * k)) w169816 w578897
  obtain ⟨J, w632629, hJ1⟩ := w224589 w720082 w532320 _ w169816
  have w123336 : (F ^ (J + 1)) *ᵥ ((E ^ k) *ᵥ v) = 0 := by rw [pow_succ', ← mulVec_mulVec]; exact hJ1
  have hc := c2 J
  rw [w123336, mulVec_zero] at hc
  have w639332 : ((J : K) + 1) * (-(μ + 2 * k) + J) = 0 := by
    have := (smul_eq_zero.1 hc.symm).resolve_right w632629
    linear_combination -this
  have w317788 : (J : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
  have hμ : μ = (J : K) - 2 * k := by
    have := (mul_eq_zero.1 w639332).resolve_left w317788
    linear_combination -this
  have hnz : ∀ j : Fin (J + 1), (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v) ≠ 0 := by
    intro j h0
    apply w632629
    have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.1 j.2
    rw [show J = (J - j) + j by omega, pow_add, ← mulVec_mulVec, h0, mulVec_zero]
  have hli : LinearIndependent K (fun j : Fin (J + 1) => (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v)) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (-H))
      (fun j : Fin (J + 1) => -(μ + 2 * k) + 2 * (j : ℕ)) ?_ _ fun j => ?_
    · intro i j hij
      have : (2 : K) * (i : ℕ) = 2 * (j : ℕ) := by simpa using hij
      have := mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this
      exact Fin.ext (by exact_mod_cast this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, w918266 w720082 w169816]), hnz j⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  refine ⟨(J : ℤ) - 2 * k, by rw [hμ]; push_cast; ring, by omega⟩

theorem w822618 {H E F : w427199 N K} (hef : E * F - F * E = H) (w805536 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : w295602 N K} (w961853 : v ≠ 0) (μ : K) (w573381 : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ |k| + 1 ≤ N := by
  obtain ⟨k, hk, w578897⟩ := w445328 hef w805536 hhf w961853 μ w573381
  obtain ⟨k', hk', w215903⟩ := w445328 (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, w805536, neg_smul])
    w961853 (-μ) (by rw [neg_mulVec, w573381, neg_smul])
  have : k' = -k := by
    have : ((k' : ℤ) : K) = ((-k : ℤ) : K) := by push_cast; rw [← hk', hk]
    exact_mod_cast this
  refine ⟨k, hk, ?_⟩
  rcases abs_cases k with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem w927757 {F : Type} [Field F] [CharZero F] (D : ℕ) (s : Multiset F) (h : ∀ ρ ∈ s, ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, s.sum = q ∧ q ≤ Multiset.card s * D ∧ ((4 : F) ∈ s → 4 ≤ q) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨q, hq, w814094, hq4⟩ := ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)
    obtain ⟨t, w250137, rfl⟩ := h a (by simp)
    refine ⟨t + q, by rw [Multiset.sum_cons, hq]; push_cast; ring, ?_, ?_⟩
    · rw [Multiset.card_cons]
      calc t + q ≤ D + Multiset.card s * D := Nat.add_le_add w250137 w814094
        _ = (Multiset.card s + 1) * D := by ring
    · intro h4
      rcases Multiset.mem_cons.1 h4 with h4 | h4
      · have : t = 4 := by exact_mod_cast h4.symm
        omega
      · have := hq4 h4
        omega

theorem w662679 {F : Type} [Field F] (f : K →+* F) {M : ℕ} (S : w427199 M K) (v : w295602 M K) :
    S.map f *ᵥ (f ∘ v) = f ∘ (S *ᵥ v) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem w273447 (S : w427199 N K) (D : ℕ)
    (hS : ∀ (ρ : AlgebraicClosure K) (v : w295602 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, S.trace = q ∧ q ≤ N * D ∧ ((∃ v : w295602 N K, v ≠ 0 ∧ S *ᵥ v = (4 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have w000881 : ∀ ρ : AlgebraicClosure K, S'.charpoly.IsRoot ρ → ∃ v, v ≠ 0 ∧ S' *ᵥ v = ρ • v := by
    intro ρ hρ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hρ
    obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hρ
    refine ⟨v, w961853, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at w573381
    rw [← w573381]
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  have w432456 : ∀ ρ ∈ S'.charpoly.roots, ∃ t : ℕ, t ≤ D ∧ ρ = t := by
    intro ρ hρ
    obtain ⟨v, w961853, w573381⟩ := w000881 ρ ((Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero).1 hρ)
    exact hS ρ v w961853 w573381
  obtain ⟨q, hq, w814094, hq4⟩ := w927757 D _ w432456
  have hcard : Multiset.card S'.charpoly.roots = N := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have w592256 : f S.trace = q := by
    rw [← hq, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [S', Matrix.trace, map_sum]
  refine ⟨q, f.injective (by rw [w592256, map_natCast]), by rw [← hcard]; exact w814094, ?_⟩
  rintro ⟨v, w961853, w573381⟩
  apply hq4
  have hv' : S' *ᵥ (f ∘ v) = (4 : AlgebraicClosure K) • (f ∘ v) := by
    rw [w662679, w573381]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have w713276 : f ∘ v ≠ 0 := by
    intro h
    apply w961853
    funext i
    have := congrFun h i
    simpa using this
  rw [Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨f ∘ v, w713276, ?_⟩
  rw [sub_mulVec, hv', sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, mulVec_diagonal]

theorem w536968 {F : Type} [Field F] (f : K →+* F) {A B C : w427199 N K} (c : K) (h : A * B - B * A = c • C) :
    A.map f * B.map f - B.map f * A.map f = f c • C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply, Matrix.smul_apply] using this

theorem w961215 {F : Type} [Field F] (f : K →+* F) {A B C : w427199 N K} (h : A * B - B * A = C) :
    A.map f * B.map f - B.map f * A.map f = C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply] using this

theorem w068558 {H E F : w427199 N K} (hef : E * F - F * E = H) (w805536 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) :
    ∃ q : ℕ, (H * H).trace = q ∧ q ≤ N ^ 3 ∧ ((∃ v : w295602 N K, v ≠ 0 ∧ H *ᵥ v = (2 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  have t1 := w961215 f hef
  have t2 := w536968 f 2 w805536
  have w823203 := w536968 f (-2) hhf
  rw [map_ofNat] at t2
  rw [map_neg, map_ofNat] at w823203
  obtain ⟨q, hq, w814094, hq4⟩ := w273447 (H * H) (N ^ 2) fun ρ v w961853 w573381 => by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
    rw [Matrix.map_mul, ← mulVec_mulVec] at w573381
    set w448691 := H.map f
    have key : ∃ μ : AlgebraicClosure K, (μ = σ ∨ μ = -σ) ∧ ∃ w, w ≠ 0 ∧ w448691 *ᵥ w = μ • w := by
      by_cases hw : w448691 *ᵥ v + σ • v = 0
      · refine ⟨-σ, Or.inr rfl, v, w961853, ?_⟩
        rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hw
      · refine ⟨σ, Or.inl rfl, _, hw, ?_⟩
        rw [mulVec_add, mulVec_smul, w573381, ← hσ, smul_add, smul_smul, pow_two, add_comm]
    obtain ⟨μ, hμ, w, hw0, hw⟩ := key
    obtain ⟨k, hk, w578897⟩ := w822618 t1 t2 w823203 hw0 μ hw
    refine ⟨k.natAbs ^ 2, ?_, ?_⟩
    · have h0 : (k.natAbs : ℤ) + 1 ≤ N := by rw [Int.natCast_natAbs]; exact w578897
      have : k.natAbs + 1 ≤ N := by exact_mod_cast h0
      calc k.natAbs ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = N ^ 2 := rfl
    · rw [← hσ]
      have : σ ^ 2 = μ ^ 2 := by rcases hμ with h | h <;> rw [h]; ring
      rw [this, hk]
      have h1 : ((k.natAbs : ℕ) : AlgebraicClosure K) = ((|k| : ℤ) : AlgebraicClosure K) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
      rw [Nat.cast_pow, h1, ← Int.cast_pow, ← Int.cast_pow, sq_abs]
  refine ⟨q, hq, by calc q ≤ N * N ^ 2 := w814094
      _ = N ^ 3 := by ring, ?_⟩
  rintro ⟨v, w961853, w573381⟩
  exact hq4 ⟨v, w961853, by rw [← mulVec_mulVec, w573381, mulVec_smul, w573381, smul_smul]; norm_num⟩

end w337784

section w990269
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {K : Type} [Field K] [CharZero K]

def w478417 (L' : w148367 n') (ψ : Matrix (Fin n') (Fin n) K) (a b : w295602 n K) : K :=
  (ψ *ᵥ a) ⬝ᵥ w825663 L' K *ᵥ (ψ *ᵥ b)
def w519619 (L : w148367 n) (e : w427199 n K) (a b : w295602 n K) : K := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
def w607091 (L : w148367 n) (L' : w148367 n') (e : w427199 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : w295602 n K) : K :=
  (q : K) * w478417 L' ψ a b - (q' : K) * w519619 L e a b

def w944870 (L : w148367 n) (L' : w148367 n') (e : w427199 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (b : w295602 n K) :
    w295602 n K →ₗ[K] K where
  toFun a := w607091 L L' e ψ q q' a b
  map_add' x y := by
    simp only [w607091, w478417, w519619, mulVec_add, add_dotProduct, w581521.L.w512220, add_mul, Matrix.trace_add]
    ring
  map_smul' c x := by
    simp only [w607091, w478417, w519619, mulVec_smul, smul_dotProduct, w581521.L.w758509, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem w847701 (e : w427199 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : w295602 n K) :
    w944870 L L' e ψ q q' b a = w607091 L L' e ψ q q' a b := rfl

theorem w907529 {e : w427199 n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e)
    (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hpa : ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ) (q q' : ℕ) (x y b : w295602 n K) :
    w607091 L L' e ψ q q' (ad L K (e *ᵥ x) *ᵥ y) b = -w607091 L L' e ψ q q' y (ad L K (e *ᵥ x) *ᵥ b) := by
  have h1 : ∀ z, ψ *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L' K (ψ *ᵥ x) *ᵥ (ψ *ᵥ z) := fun z => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := w900903 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (w948028 hX z).symm
  have w674330 : w478417 L' ψ (ad L K (e *ᵥ x) *ᵥ y) b = -w478417 L' ψ y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [w478417]
    rw [h1, h1, w581521.L.w519622]
  have w399631 : w519619 L e (ad L K (e *ᵥ x) *ᵥ y) b = -w519619 L e y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [w519619]
    rw [h2, h2, w581521.L.w343292, w581521.L.w343292]
    set X := ad L K (e *ᵥ x)
    set Y := ad L K (e *ᵥ y)
    set Z := ad L K (e *ᵥ b)
    have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
      rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [key]; ring
  simp only [w607091]
  rw [w674330, w399631]; ring

theorem w551885 {e : w427199 n K} (ψ : Matrix (Fin n') (Fin n) K) (he : e * e = e)
    (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (q q' : ℕ) (a b : w295602 n K) :
    w607091 L L' e ψ q q' a b = w607091 L L' e ψ q q' b a := by
  have hA := w900903 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  have s2 : w519619 L e a b = w519619 L e b a := by
    simp only [w519619]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]
  have s1 : w478417 L' ψ a b = w478417 L' ψ b a := w581521.L.w198395 _ _
  simp only [w607091]; rw [s1, s2]

theorem w382439 {e : w427199 n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e) (hpe : ψ * e = ψ) (q q' : ℕ)
    (a b : w295602 n K) : w607091 L L' e ψ q q' (e *ᵥ a) b = w607091 L L' e ψ q q' a b := by
  have h1 : ψ *ᵥ (e *ᵥ a) = ψ *ᵥ a := by rw [mulVec_mulVec, hpe]
  have h2 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
  simp only [w607091, w478417, w519619]
  rw [h1, h2]

theorem w230976 {e : w427199 n K} (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a : w295602 n K) :
    w607091 L L' e ψ q q' a 0 = 0 := by
  simp [w607091, w478417, w519619, w581521.L.w611040]

theorem w755096 {N : ℕ} (S : w427199 N K) (x w : w295602 N K) (a : K) (h1 : S *ᵥ x = a • w) (h2 : S *ᵥ w = a • w) :
    (S * S * S - (5 : K) • (S * S) + (4 : K) • S) *ᵥ x = (a * (a * a) - 5 * (a * a) + 4 * a) • w := by
  have e1 : S *ᵥ (S *ᵥ x) = (a * a) • w := by rw [h1, mulVec_smul, h2, smul_smul]
  have e2 : S *ᵥ (S *ᵥ (S *ᵥ x)) = (a * (a * a)) • w := by rw [e1, mulVec_smul, h2, smul_smul, mul_assoc]
  simp only [add_mulVec, sub_mulVec, w020488, ← mulVec_mulVec]
  rw [e2, e1, h1]
  simp only [smul_smul, add_smul, sub_smul]

theorem w802622 {N : ℕ} (S : w427199 N K) (hP : S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0) :
    ∀ (ρ : AlgebraicClosure K) (v : w295602 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ 4 ∧ ρ = t := by
  intro ρ v w961853 w573381
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have hP' : S' * S' * S' - (5 : AlgebraicClosure K) • (S' * S') + (4 : AlgebraicClosure K) • S' = 0 := by
    ext i j
    have := congrArg (fun M => f (M i j)) hP
    simpa [S', Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, map_ofNat] using this
  have := w755096 S' v v ρ w573381 w573381
  rw [hP', zero_mulVec] at this
  have hr := (smul_eq_zero.1 this.symm).resolve_right w961853
  have h3 : ρ * ((ρ - 1) * (ρ - 4)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h3 with h | h
  · exact ⟨0, by norm_num, by simp [h]⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨4, le_refl _, by simp [sub_eq_zero.1 h]⟩

end w990269

section w749616
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (w295602 n K)}
  (R : w288919 L T)

theorem w260249 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (w721173 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.w571971 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) : -2 ≤ R.A i j ∧ R.A i j ≤ 2 := by
  by_cases h1 : j = i
  · subst h1; rw [w346566]; norm_num
  by_cases h2 : j = R.w571971 i
  · subst h2; rw [w852610]; norm_num
  have := w980451 R he w900903 hT w721173 hi j h1 h2
  rw [abs_le] at this
  constructor <;> omega

theorem w781947 {e : w427199 n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hnab : ∃ a, ad L K (e *ᵥ a) * e ≠ 0) : ∃ i, e *ᵥ R.z i = R.z i := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha⟩ := hnab
  apply ha
  have hy : ∀ y, e *ᵥ y ∈ T := by
    intro y
    have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd]
    refine Submodule.add_mem _ (w327595 R hT (R.dec y).1) (Submodule.sum_mem _ fun j _ => ?_)
    obtain ⟨c, hc⟩ := w259038 R j y
    rw [hc, mulVec_smul, (w258246 R he hT j).resolve_left (h j), smul_zero]
    exact Submodule.zero_mem _
  refine w720728 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  exact (R.w648953 _ (hy a)).1 _ (hy y)

theorem w301541 {e : w427199 n K} (he : e * e = e) (w900903 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (w721173 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.w571971 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    let S := ad L K (R.c i) * ad L K (R.c i) * e
    S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0 := by
  intro S
  have hS : ∀ x, S *ᵥ x = ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ (e *ᵥ x)) := fun x => by
    simp only [S, ← mulVec_mulVec]
  have w634621 : ∀ x, S *ᵥ (e *ᵥ x) = S *ᵥ x := fun x => by
    rw [hS, hS]
    have h2 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
    rw [h2]
  refine w720728 fun y => ?_
  rw [zero_mulVec]
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy, mulVec_add, mulVec_sum]
  have ht : S *ᵥ (y - ∑ j, R.π j *ᵥ y) = (0 : K) • (y - ∑ j, R.π j *ᵥ y) := by
    rw [hS, (R.w648953 _ (w939428 R i)).1 _ (w327595 R hT (R.dec y).1), mulVec_zero, zero_smul]
  rw [w755096 S _ _ 0 ht ht]
  simp only [mul_zero, sub_zero, add_zero, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := w259038 R j y
  rw [hc, mulVec_smul]
  have w808970 : ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • R.z j := by
    rw [((R.w648953 _ (w939428 R i)).2 j).1, mulVec_smul, ((R.w648953 _ (w939428 R i)).2 j).1, smul_smul, w045045]
  have h1 : S *ᵥ R.z j = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by
    rw [hS]
    rcases w258246 R he hT j with hj | hj
    · rw [hj, w808970]
    · rw [hj, mulVec_zero, mulVec_zero, smul_zero]
  have h2 : S *ᵥ (e *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by rw [w634621, h1]
  rw [w755096 S _ _ _ h1 h2]
  obtain ⟨w747348, w583709⟩ := w260249 R he w900903 hT w721173 hi j
  have hA : (R.A i j * R.A i j) * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) - 5 * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) +
      4 * (R.A i j * R.A i j) = 0 := by
    interval_cases (R.A i j) <;> norm_num
  have hA' : ((R.A i j : K) * R.A i j) * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) -
      5 * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) + 4 * ((R.A i j : K) * R.A i j) = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hA
  rw [hA', zero_smul, smul_zero]

theorem w961721 {e : w427199 n K} {e' : w427199 n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : v071449 L L' e e' ψ) (w721173 : R.w812906 e) :
    ∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ w825663 L' K *ᵥ ψ *ᵥ b =
      q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := by
  have hinj := w165161 hp
  obtain ⟨⟨he, -, w900903, hnab, w817391⟩, -, hpe, -, hpa⟩ := hp
  obtain ⟨hT, w347418, -⟩ := w721173
  obtain ⟨i, hi⟩ := w781947 R he hT hnab
  have hng := w407094 R he w900903 hT hi
  have w682459 := w930729 R he w900903 hT hi
  have hψ : ∀ a, e *ᵥ a = a → ∀ y, ψ *ᵥ (ad L K a *ᵥ y) = ad L' K (ψ *ᵥ a) *ᵥ (ψ *ᵥ y) := by
    intro a ha y
    have := hpa a
    rw [ha] at this
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
  have w009678 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.w648953 _ (w939428 R i)).2 i).1, w445955]
  obtain ⟨q, hq, hqb, hq4⟩ := w273447 (ad L K (R.c i) * ad L K (R.c i) * e) 4
    (w802622 _ (w301541 R he w900903 hT w347418 hi))
  have w379607 : 4 ≤ q := hq4 ⟨R.z i, w449191 R i, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hi, w009678, mulVec_smul, w009678, smul_smul]; norm_num⟩
  have hpc : ψ *ᵥ R.c i = ad L' K (ψ *ᵥ R.z i) *ᵥ (ψ *ᵥ R.z (R.w571971 i)) := hψ _ hi _
  have u1 : ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.z (R.w571971 i)) - ad L' K (ψ *ᵥ R.z (R.w571971 i)) * ad L' K (ψ *ᵥ R.z i) =
      ad L' K (ψ *ᵥ R.c i) := by rw [hpc, w581521.L.w343292]
  have w780697 : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z i) - ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.c i) =
      (2 : K) • ad L' K (ψ *ᵥ R.z i) := by
    rw [← w581521.L.w343292, ← hψ _ w682459, w009678, mulVec_smul, w581521.L.w758509]
  have w991243 : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z (R.w571971 i)) - ad L' K (ψ *ᵥ R.z (R.w571971 i)) * ad L' K (ψ *ᵥ R.c i) =
      (-2 : K) • ad L' K (ψ *ᵥ R.z (R.w571971 i)) := by
    rw [← w581521.L.w343292, ← hψ _ w682459, ((R.w648953 _ (w939428 R i)).2 (R.w571971 i)).1, ((R.w648953 _ (w939428 R i)).2 i).2, w445955,
      mulVec_smul, w581521.L.w758509]
  obtain ⟨q', hq', w932598, w002894⟩ := w068558 u1 w780697 w991243
  have w049421 : 4 ≤ q' := w002894 ⟨ψ *ᵥ R.z i, fun h => w449191 R i (hinj _ hi h), by
    rw [← hψ _ w682459, w009678, mulVec_smul]⟩
  refine ⟨q, q', by omega, by omega, by omega, w932598, ?_⟩
  have hcc : w607091 L L' e ψ q q' (R.c i) (R.c i) = 0 := by
    simp only [w607091, w478417, w519619]
    rw [w581521.L.w891079, hq', w682459, hq]; ring
  have w246035 := w907529 (L' := L') he w900903 hpa q q'
  have w414939 := w551885 (L' := L') ψ he w900903 q q'
  have w537539 : ∀ (c : K) a b, w607091 L L' e ψ q q' (c • a) b = c * w607091 L L' e ψ q q' a b := fun c a b => by
    rw [← w847701, map_smul, w847701, smul_eq_mul]
  have w530635 : ∀ (c : K) a b, w607091 L L' e ψ q q' a (c • b) = c * w607091 L L' e ψ q q' a b := fun c a b => by
    rw [w414939, w537539, w414939]
  have w833574 : ∀ b, w607091 L L' e ψ q q' 0 b = 0 := fun b => by rw [← w847701, map_zero]
  have w750152 : ∀ a b, w607091 L L' e ψ q q' a (e *ᵥ b) = w607091 L L' e ψ q q' a b := fun a b => by
    rw [w414939, w382439 he hpe, w414939]
  have hzs : ∀ s ∈ T, w607091 L L' e ψ q q' (R.z i) s = 0 := by
    intro s hs
    have h := w246035 (R.c i) (R.z i) s
    rw [w682459, w009678, (R.w648953 _ (w939428 R i)).1 s hs, w230976, neg_zero, w537539] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have w815141 : w607091 L L' e ψ q q' (R.z i) (R.z (R.w571971 i)) = 0 := by
    have h := w246035 (R.z i) (R.z (R.w571971 i)) (R.c i)
    have e0 : ad L K (R.z i) *ᵥ R.z (R.w571971 i) = R.c i := rfl
    have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by
      rw [w581521.L.w605519, w009678, neg_smul]
    rw [hi, e0, hcc, e1, w414939, w537539] at h
    have h2 : (2 : K) * w607091 L L' e ψ q q' (R.z i) (R.z (R.w571971 i)) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have w004750 : ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.w571971 i → w607091 L L' e ψ q q' (R.z i) (R.z j) = 0 := by
    intro j hj hj2
    have : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.w571971 i) fun s hs => by rw [((R.w648953 s hs).2 i).2]; linear_combination hc s hs)
    obtain ⟨s, hs, w713276⟩ := this
    have hs' := w327595 R hT hs
    have h := w246035 s (R.z i) (R.z j)
    rw [((R.w648953 _ hs').2 i).1, ((R.w648953 _ hs').2 j).1, w507259 R w900903 hT hi hs, w507259 R w900903 hT hj hs, w537539, w530635] at h
    have h2 : (R.α i s + R.α j s) * w607091 L L' e ψ q q' (R.z i) (R.z j) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left w713276
  have w976004 : ∀ b, w607091 L L' e ψ q q' (R.z i) b = 0 := by
    intro b
    rw [← w750152, w414939]
    have hd : e *ᵥ b = e *ᵥ (b - ∑ j, R.π j *ᵥ b) + ∑ j, e *ᵥ (R.π j *ᵥ b) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd, ← w847701, map_add, map_sum, w847701, w414939, hzs _ (w327595 R hT (R.dec b).1), zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [w847701]
    obtain ⟨c, hc⟩ := w259038 R j b
    rw [hc, mulVec_smul, w537539]
    rcases w258246 R he hT j with hj | hj
    · rw [hj, w414939]
      by_cases hj2 : j = R.w571971 i
      · subst hj2; rw [w815141, mul_zero]
      · rw [w004750 j hj hj2, mul_zero]
    · rw [hj, w833574, mul_zero]
  let V : Submodule K (w295602 n K) := LinearMap.range e.mulVecLin ⊓ ⨅ b, LinearMap.ker (w944870 L L' e ψ q q' b)
  have w969725 : ∀ y, y ∈ V ↔ e *ᵥ y = y ∧ ∀ b, w607091 L L' e ψ q q' y b = 0 := by
    intro y
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range,
      Matrix.mulVecLin_apply, w847701]
    constructor
    · rintro ⟨⟨y', hy'⟩, h⟩
      exact ⟨by rw [← hy', mulVec_mulVec, he], h⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨y, h1⟩, h⟩
  have w525143 : V ≤ LinearMap.range e.mulVecLin := inf_le_left
  have w684189 : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨w681325, hD⟩ := (w969725 y).1 hy
    have w284325 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine (w969725 _).2 ⟨by rw [← w948028 (w900903 _ w284325) y, w681325], fun b => ?_⟩
    rw [w246035, hD, neg_zero]
  have w850854 : R.z i ∈ V := (w969725 _).2 ⟨hi, w976004⟩
  rcases w817391 V w525143 w684189 with h0 | h1
  · exfalso
    rw [h0] at w850854
    exact w449191 R i ((Submodule.mem_bot K).1 w850854)
  · intro a b
    have : e *ᵥ a ∈ V := by rw [h1]; exact ⟨a, rfl⟩
    have h2 := ((w969725 _).1 this).2 b
    rw [w382439 he hpe] at h2
    exact sub_eq_zero.1 h2

theorem w426126 : w374916 := by
  intro n n' L L' K _ _ T R e e' ψ _ _ hp w721173
  have hp' := hp
  have hsl' := w721173
  obtain ⟨hT, w347418, -⟩ := hsl'
  obtain ⟨⟨he, -, w900903, -, -⟩, -, -, -, -⟩ := hp'
  exact ⟨w165161 hp, w961721 R hp w721173, fun s hs => w327595 R hT hs, fun i => ⟨w258246 R he hT i,
    w003998 R he w900903 hT w347418 i, fun hi => ⟨w407094 R he w900903 hT hi, w568238 R he w900903 hT w347418 hi,
      fun j h1 h2 => w980451 R he w900903 hT w347418 hi j h1 h2⟩⟩⟩

end w749616

end w581521.w608183
