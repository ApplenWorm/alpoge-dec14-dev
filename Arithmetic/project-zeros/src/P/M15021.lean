module

public import P.M62985

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

namespace w742318

section w406757

variable {A : Type} [CommRing A]

theorem w296805 (a c i j e : ℕ) (h : c + j ≤ i) :
    w165934 (Polynomial.X ^ a : A[X]) i e * w165934 (Polynomial.X ^ c) j i = w165934 (Polynomial.X ^ (a + c)) j e := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [w165934, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨c + n, by have := n.isLt; omega⟩]
  · simp [add_assoc]
  · intro m _ hm
    have hm' : (m : ℕ) ≠ c + n := fun h' => hm (Fin.ext h')
    simp [hm']
  · simp

theorem w321792 (b c i j : ℕ) (h : b ≤ c) :
    trunc A b i * w165934 (Polynomial.X ^ c : A[X]) j i = 0 := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [trunc, w165934, ← pow_add, Polynomial.coeff_X_pow, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hr := r.isLt
  by_cases h1 : (r : ℕ) = m
  · have h2 : ¬ ((m : ℕ) = c + n) := by omega
    simp [h2]
  · simp [h1]

theorem w001270 (a i e : ℕ) (h : a + i ≤ e) :
    w996693 A (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)) * w165934 (Polynomial.X ^ a : A[X]) i e = 1 := by
  ext m n
  erw [Matrix.mul_apply]
  simp only [w996693, w165934, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨a + m, by have := m.isLt; omega⟩]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro r _ hr
    simp [hr]
  · simp

theorem w484019 (e : ℕ) : w165934 (Polynomial.X ^ 0 : A[X]) e e = 1 := by
  ext r n
  simp [w165934, Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

end w406757

section w962366

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w611118 (a i e : ℕ) (h : a + i ≤ e) :
    ((⊥ : M.Sub (Fin e)).v663963 (w165934 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc ((⊥ : M.Sub (Fin e)).v663963 (w165934 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i))
      ≤ (((⊥ : M.Sub (Fin i)).v663963
          (w996693 K (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)))).v663963
          (w165934 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) := v747052.Sub.v698166 _ bot_le
    _ = ⊥ := by rw [v747052.Sub.v915491, w001270 a i e h, v747052.Sub.w814341]

theorem w471568 (a i e : ℕ) (h : a + i ≤ e) (S : M.Sub (Fin i)) :
    w322504.w553964 (S.map (w165934 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin e)) = w322504.w553964 S := by
  have hl := w322504.w361357 (w165934 (Polynomial.X ^ a : K[X]) i e) S
  rw [w611118 a i e h, inf_bot_eq, w322504.w629957, add_zero] at hl
  exact hl.symm

theorem w570039 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι K}
    (ht : ((⊥ : M.Sub κ).v663963 t : M.Sub ι) = ⊥) (T : M.Sub κ) (K₀ : M.Sub ι) :
    ((T ⊔ K₀.map t).v663963 t : M.Sub ι) = T.v663963 t ⊔ K₀ := by
  have hinj : ∀ S : M.Sub ι, ((S.map t).v663963 t : M.Sub ι) = S := fun S => by
    rw [v747052.Sub.v466605, ht, sup_bot_eq]
  calc ((T ⊔ K₀.map t).v663963 t : M.Sub ι)
      = ((((T ⊔ K₀.map t).v663963 t : M.Sub ι).map t).v663963 t : M.Sub ι) := (hinj _).symm
    _ = (((T.v663963 t ⊔ K₀ : M.Sub ι)).map t).v663963 t := by
        rw [v747052.Sub.v116500, v747052.Sub.v732127, v747052.Sub.v116500,
          (inf_sup_assoc_of_le T (v747052.Sub.v146988 t (le_top : K₀ ≤ ⊤)))]
    _ = T.v663963 t ⊔ K₀ := hinj _

theorem w621370 (b i : ℕ) (hb : b ≤ i) :
    ((⊥ : M.Sub (Fin b)).v663963 (trunc K b i) : M.Sub (Fin i)) =
      (⊤ : M.Sub (Fin (i - b))).map (w165934 (Polynomial.X ^ b : K[X]) (i - b) i) := by
  refine le_antisymm ?_ ?_
  · rw [v747052.Sub.v186788]
    intro x hx
    rw [v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot] at hx
    rw [v747052.Sub.v501117]
    refine ⟨fun m => x ⟨m + b, by have := m.isLt; omega⟩, by simp, ?_⟩
    funext r
    rw [w830422]
    simp only [w165934, ← pow_add, Polynomial.coeff_X_pow]
    by_cases hr : b ≤ (r : ℕ)
    · rw [Finset.sum_eq_single ⟨r - b, by have := r.isLt; omega⟩]
      · rw [ite_eq_left (by dsimp only; omega), one_smul]
        congr 1
        ext
        dsimp only
        omega
      · intro m _ hm
        rw [ite_eq_right, zero_smul]
        intro h'
        apply hm
        ext
        dsimp only
        omega
      · simp
    · rw [Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), zero_smul]]
      have h0 := congrFun hx ⟨r, by omega⟩
      rw [w830422, Finset.sum_eq_single r] at h0
      · simpa [trunc] using h0.symm
      · intro m _ hm
        rw [trunc, ite_eq_right, zero_smul]
        intro h'
        exact hm (Fin.ext h'.symm)
      · simp
  · rw [v747052.Sub.w122697, v747052.Sub.v915491, w321792 b b i (i - b) le_rfl,
      v747052.Sub.v306500]

theorem w835029 (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {q e : ℕ}
    (h : q ≤ e) : (𝔟.w324956 g e).v663963 (w165934 (Polynomial.X ^ (e - q) : K[X]) q e) = 𝔟.w324956 g q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact 𝔟.w646632 hg q n

end w962366

theorem w287273 {w669257 b i : ℕ} (w457901 : b ∣ 2 * w669257) (hi : i ∈ w897269 w669257 b) :
    b ≤ i ∧ i ≤ 2 * w669257 := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
  rw [Finset.mem_Icc] at ht
  refine ⟨Nat.le_mul_of_pos_left b (by omega), ?_⟩
  calc t * b ≤ 2 * w669257 / b * b := Nat.mul_le_mul_right b ht.2
    _ = 2 * w669257 := Nat.div_mul_cancel w457901

theorem w486773 {w669257 b i j : ℕ} (hj : j ∈ w897269 w669257 b) (hi : i ∈ w897269 w669257 b) (h : j < i) :
    j + b ≤ i := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
  have hst : s < t := Nat.lt_of_mul_lt_mul_right h
  calc s * b + b = (s + 1) * b := by ring
    _ ≤ t * b := Nat.mul_le_mul_right b hst

end w742318

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

open w742318 in
theorem w033504 {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257) {B : ℕ → w657597 A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).w015542) (v : Fin k) {i : ℕ} (hi : i ∈ w897269 F.w669257 b) :
    (((F.w758987 b B v).v663963 (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - i)) i (2 * F.w669257))).map
        (trunc ℚ b i) : A.M.Sub (Fin b)) = (B i).w324956 (F.E.g v) b := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  obtain ⟨w521748, w911876⟩ := w287273 w457901 hi
  apply le_antisymm
  · have key : F.w758987 b B v ≤ (B i).w324956 (F.E.g v) (2 * F.w669257) ⊔
        (((⊥ : A.M.Sub (Fin b)).v663963 (trunc ℚ b i) : A.M.Sub (Fin i)).map
          (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - i)) i (2 * F.w669257)) : A.M.Sub (Fin (2 * F.w669257))) := by
      unfold w831772.w758987 w408787
      refine iSup₂_le fun j hj => ?_
      obtain ⟨hbj, w627974⟩ := w287273 w457901 hj
      rcases le_or_gt i j with hij | hji
      · refine le_sup_of_le_left ?_
        rw [v747052.Sub.w122697, w835029 (B i) hg w627974]
        exact w657597.w724590 (hB hij) _ _
      · refine le_sup_of_le_right ?_
        have w328243 := w486773 hj hi hji
        calc _ ≤ ((⊤ : A.M.Sub (Fin j)).map (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - j)) j (2 * F.w669257)) :
                A.M.Sub (Fin (2 * F.w669257))) := v747052.Sub.v146988 _ le_top
          _ = (((⊤ : A.M.Sub (Fin j)).map (w165934 ((Polynomial.X : ℚ[X]) ^ (i - j)) j i) : A.M.Sub (Fin i)).map
                (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - i)) i (2 * F.w669257)) : A.M.Sub (Fin (2 * F.w669257))) := by
              rw [v747052.Sub.v708928]
              erw [w296805 (2 * F.w669257 - i) (i - j) i j (2 * F.w669257) (by omega)]
              rw [show 2 * F.w669257 - i + (i - j) = 2 * F.w669257 - j by omega]
          _ ≤ _ := by
              refine v747052.Sub.v146988 _ ?_
              rw [v747052.Sub.w122697, v747052.Sub.v915491]
              erw [w321792 b (i - j) i j (by omega)]
              rw [v747052.Sub.v306500]
    have hK := w570039 (M := A.M)
      (w611118 (2 * F.w669257 - i) i (2 * F.w669257) (by omega))
      ((B i).w324956 (F.E.g v) (2 * F.w669257)) ((⊥ : A.M.Sub (Fin b)).v663963 (trunc ℚ b i))
    rw [w835029 (B i) hg w911876] at hK
    calc _ ≤ ((((B i).w324956 (F.E.g v) i ⊔ (⊥ : A.M.Sub (Fin b)).v663963 (trunc ℚ b i))).map
            (trunc ℚ b i) : A.M.Sub (Fin b)) :=
          v747052.Sub.v146988 _ ((v747052.Sub.v698166 _ key).trans hK.le)
      _ ≤ _ := by
          rw [v747052.Sub.v732127, (B i).w147143 hg w521748]
          exact sup_le le_rfl (((v747052.Sub.w122697 (B := ⊥)).2 le_rfl).trans bot_le)
  · rw [← (B i).w147143 hg w521748]
    refine v747052.Sub.v146988 _ (v747052.Sub.w122697.1 ?_)
    unfold w831772.w758987 w408787
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ w897269 F.w669257 b) =>
      (((B j).w324956 (F.E.g v) j).map (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - j)) j (2 * F.w669257)) :
        A.M.Sub (Fin (2 * F.w669257)))) i hi le_rfl

open w742318 in
theorem w434529 {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257) {B : ℕ → w657597 A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).w015542) (v : Fin k) :
    w322504.w553964 (F.w758987 b B v) = b * ∑ i ∈ w897269 F.w669257 b, (B i).v857391 := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  have hm : 2 * F.w669257 / b * b = 2 * F.w669257 := Nat.div_mul_cancel w457901
  have step : ∀ s, s ≤ 2 * F.w669257 / b →
      w322504.w553964 (F.w758987 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
        (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - s * b)) (s * b) (2 * F.w669257)) : A.M.Sub (Fin (2 * F.w669257))))
        = b * ∑ t ∈ Finset.Icc 1 s, (B (t * b)).v857391 := by
    intro s
    induction s with
    | zero =>
      intro _
      have w802162 : ∀ j, j = 0 →
          ((⊤ : A.M.Sub (Fin j)).map (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - j)) j (2 * F.w669257)) :
            A.M.Sub (Fin (2 * F.w669257))) = ⊥ := by
        rintro j rfl
        have h0 : (⊤ : A.M.Sub (Fin 0)) = ⊥ := by
          ext x
          simp only [v747052.Sub.v909321, v747052.Sub.v254729, Submodule.mem_top, Submodule.mem_bot, true_iff]
          exact Subsingleton.elim _ _
        rw [h0, v747052.Sub.v985778]
      rw [w802162 _ (Nat.zero_mul b), inf_bot_eq, w322504.w629957]
      simp
    | succ s ih =>
      intro hs
      have e1 : (s + 1) * b = s * b + b := by ring
      have hi : (s + 1) * b ∈ w897269 F.w669257 b :=
        Finset.mem_image.2 ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, hs⟩, rfl⟩
      obtain ⟨w521748, w911876⟩ := w287273 w457901 hi
      have w303194 : ∀ j, j = s * b →
          F.w758987 b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - j)) j (2 * F.w669257)) :
            A.M.Sub (Fin (2 * F.w669257))) =
          F.w758987 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - s * b)) (s * b) (2 * F.w669257)) : A.M.Sub (Fin (2 * F.w669257))) := by
        rintro j rfl
        rfl
      have hC : F.w758987 b B v ⊓ ((⊤ : A.M.Sub (Fin ((s + 1) * b))).map
            (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - (s + 1) * b)) ((s + 1) * b) (2 * F.w669257)) :
              A.M.Sub (Fin (2 * F.w669257))) =
          (((F.w758987 b B v).v663963 (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - (s + 1) * b)) ((s + 1) * b) (2 * F.w669257)) :
            A.M.Sub (Fin ((s + 1) * b))).map
            (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - (s + 1) * b)) ((s + 1) * b) (2 * F.w669257))) := by
        rw [v747052.Sub.v116500, inf_comm]
      have e2 : ((((F.w758987 b B v).v663963
            (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - (s + 1) * b)) ((s + 1) * b) (2 * F.w669257)) :
              A.M.Sub (Fin ((s + 1) * b))) ⊓ (⊥ : A.M.Sub (Fin b)).v663963 (trunc ℚ b ((s + 1) * b))).map
            (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - (s + 1) * b)) ((s + 1) * b) (2 * F.w669257)) :
              A.M.Sub (Fin (2 * F.w669257))) =
          F.w758987 b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - s * b)) (s * b) (2 * F.w669257)) : A.M.Sub (Fin (2 * F.w669257))) := by
        rw [w621370 b _ w521748, inf_comm, v747052.Sub.w394889, v747052.Sub.v708928]
        erw [w296805 (2 * F.w669257 - (s + 1) * b) b ((s + 1) * b) ((s + 1) * b - b) (2 * F.w669257) (by omega)]
        rw [show 2 * F.w669257 - (s + 1) * b + b = 2 * F.w669257 - ((s + 1) * b - b) by omega, inf_comm]
        exact w303194 _ (by omega)
      rw [hC, w471568 _ _ _ (by omega), w322504.w361357 (trunc ℚ b ((s + 1) * b)),
        F.w033504 hb w457901 hB hfin v hi, (B _).w476950 hg b,
        ← w471568 (M := A.M) (2 * F.w669257 - (s + 1) * b) ((s + 1) * b) (2 * F.w669257) (by omega) (_ ⊓ _),
        e2, ih (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      ring
  have w491845 : ∀ j, j = 2 * F.w669257 →
      F.w758987 b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (w165934 ((Polynomial.X : ℚ[X]) ^ (2 * F.w669257 - j)) j (2 * F.w669257)) :
        A.M.Sub (Fin (2 * F.w669257))) = F.w758987 b B v := by
    rintro j rfl
    rw [Nat.sub_self]
    erw [w484019]
    rw [v747052.Sub.v117787, inf_top_eq]
  rw [← w491845 _ hm, step _ le_rfl, w897269,
    Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h]

end w831772

end w920300.w403676
