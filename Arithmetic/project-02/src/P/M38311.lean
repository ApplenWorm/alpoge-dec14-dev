import P.M40050

noncomputable section

namespace w439130.w902588.v581810

open scoped Classical

namespace w281720

variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F)

theorem v956721 (n : ℤ) (a : Derivation ℤ F F) (f g : F) : v056009 X n a (f + g) = v056009 X n a f + v056009 X n a g := by
  unfold v056009
  rw [map_add]
  ring

theorem w575083 {n : ℤ} {z : F} {P : w877358 k F}
    (w081924 : ∀ i f g, P.v010477 z i (f + g) = P.v010477 z i f + P.v010477 z i g) (i : ℤ) (f g : F) :
    v325187 X n z P i (f + g) = v325187 X n z P i f + v325187 X n z P i g := by
  unfold v325187
  rw [add_div, w081924]

theorem w051152 {z : F} {P : w877358 k F}
    (w081924 : ∀ i f g, P.v010477 z i (f + g) = P.v010477 z i f + P.v010477 z i g) (i : ℤ) (f g : F) :
    P.v010477 z i (f - g) = P.v010477 z i f - P.v010477 z i g := by
  have h := w081924 i (f - g) g
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem w267873 {n : ℤ} {z : F} {P : w877358 k F} (w112245 : ∀ i f, P.v494659 i f ↔ ∀ l < i, P.v010477 z l f = 0)
    (w157548 : ∀ (n i : ℤ) q, P.v494659 (i - n * X.K P) q ↔ P.v494659 i (q / X.D z ^ n)) {M : ℤ} {f : F}
    (hf : P.v494659 (-(n * X.K P) - M) f) {l : ℤ} (hl : l < -M) : v325187 X n z P l f = 0 := by
  have h := (w157548 n (-M) f).1 (by rwa [show -M - n * X.K P = -(n * X.K P) - M by ring])
  exact (w112245 _ _).1 h l hl

theorem w348324 {n : ℤ} {z : F} {P : w877358 k F}
    (w081924 : ∀ i f g, P.v010477 z i (f + g) = P.v010477 z i f + P.v010477 z i g)
    (hshift : ∀ (i j : ℤ) f, P.v010477 z i (z ^ j * f) = P.v010477 z (i - j) f)
    (hconst : ∀ i c, P.v010477 z i (algebraMap k F c) = if i = 0 then c else 0)
    (w112245 : ∀ i f, P.v494659 i f ↔ ∀ l < i, P.v010477 z l f = 0)
    (w157548 : ∀ (n i : ℤ) q, P.v494659 (i - n * X.K P) q ↔ P.v494659 i (q / X.D z ^ n)) (hDz : X.D z ≠ 0)
    {e : ℕ → F} (he : ∀ i j, v325187 X n z P (w571971 i) (e j) = if i = j then 1 else 0) (j : ℕ) :
    P.v494659 (-(n * X.K P)) (e j - z ^ w571971 j * X.D z ^ n) := by
  rw [show -(n * X.K P) = 0 - n * X.K P by ring, w157548, w112245]
  intro l hl
  have hl' : l = w571971 (-l - 1).toNat := by unfold w571971; omega
  have h1 : P.v010477 z (l - w571971 j) 1 = if l - w571971 j = 0 then 1 else 0 := by simpa using hconst (l - w571971 j) 1
  have h2 : P.v010477 z l (e j / X.D z ^ n) = if (-l - 1).toNat = j then 1 else 0 := by
    have h := he (-l - 1).toNat j
    unfold v325187 at h
    rwa [← hl'] at h
  rw [sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), w051152 w081924, hshift, h1, h2]
  split_ifs with ha hb hb <;> first | (exfalso; unfold w571971 at *; omega) | simp

end w281720

open w281720 in
theorem w603203 : w498333 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift w920755 hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.v494659 0 (a (z' P)) := by
    intro P hP w883164
    have hp := P.w768506 hL.w477299
    refine (((hO k F X d a hlift).2 P P.v901826 hp).2.1 (w920755.2 P w883164) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => w920755.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases w883164 : P ∈ D
    · rw [hz P w883164]
      exact P.w826404 (by omega) (w920755.1 P w883164).2
    · exact P.w826404 (by omega) (hnew P hP w883164)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.v494659 (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      v325187 X n (z' P) P l (v056009 X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, w112245, -, -, -, w157548, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases w883164 : P ∈ D
    · simp only [w883164, ↓reduceIte] at hl
      exact w267873 X w112245 w157548 ((h1 N (by rw [hz P w883164]; exact (w920755.1 P w883164).2) _ f hf).2 n) hl
    · simp only [w883164, ↓reduceIte, Nat.cast_zero] at hl
      exact w267873 X w112245 w157548 (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP w883164) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      v325187 X n (z' P) P (w571971 j) (v056009 X n a (e' P j)) - P.v010477 (z' P) 1 (a (z' P)) * ((w571971 j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨w081924, -, hshift, hconst, w112245, -, -, -, w157548, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.w489988 hL.w041664 hL.w348956 hL.w302471 P (hz' P hP)
    have hreg := w348324 X w081924 hshift hconst w112245 w157548 hDz (fun i j => ((hpe P hP) j).2 i) j
    have hsplit : e' P j = (e' P j - z' P ^ w571971 j * X.D (z' P) ^ n) + z' P ^ w571971 j * X.D (z' P) ^ n := by ring
    rw [hsplit, w281720.v956721, w575083 X w081924, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (w571971 j) (w571971 j)]
    · simp
    · unfold w571971
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : w877358 k F), P.v494659 (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.w335429 k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, w304552⟩ := hτ
  unfold w638679 w725249
  beta_reduce at hm1 w304552 ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, w304552.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z' x) x (w571971 j) (v056009 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', v325187 X n (z' x) x (w571971 j) (v056009 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ w525050 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at w525050; unfold w571971; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold w571971; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (v325187 X n (z x) x (w571971 j) (v056009 X n a (e x j)) -
          x.v010477 (z x) 1 (a (z x)) * ((w571971 j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (v325187 X n (z' x) x (w571971 j) (v056009 X n a (e' x j)) -
          x.v010477 (z' x) 1 (a (z' x)) * ((w571971 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (v325187 X n (z' x) x (w571971 j) (v056009 X n a (e' x j)) -
          x.v010477 (z' x) 1 (a (z' x)) * ((w571971 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ w525050 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using w525050)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

end w439130.w902588.v581810
