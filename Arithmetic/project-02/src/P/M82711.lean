import P.M40050

namespace w439130.w902588.v581810

open scoped Classical

namespace w895685

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w573381 (X : Frame k F) (f h : F) : v048733 X f h = f * X.D h := rfl

theorem w710134 (P : w877358 k F) (z : F) {i : ℤ} {f : F} (h : i < P.v121985 f) : P.v010477 z i f = 0 := by
  unfold w877358.v010477; rw [if_pos h]

theorem w682819 (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem w878339 (hC : w325526) (P : w877358 k F) (n : ℤ) : P.v494659 0 (n : F) := by
  have := P.w133803 hC.w041664 (n : k)
  rwa [map_intCast] at this

end w895685

open w895685 in
theorem w393820 : w138038 := by
  intro hC co la k F _ _ _ _ X d a ha
  have hM := hC.w633397; have hA := hC.w252861
  refine ⟨?_, fun P z hz => ?_⟩
  · let Z : F → Finset (w877358 k F) := fun f => if hf : f = 0 then ∅ else (hC.w907986 k F f hf).toFinset
    have w512847 : ∀ f P, P ∉ Z f → P.v494659 0 f := by
      intro f P hP
      by_cases hf : f = 0
      · exact Or.inl hf
      · right
        simp only [Z, dif_neg hf, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hP
        omega
    let D := X.K.support ∪ Z X.x ∪ Z (a X.x)
    refine ⟨D, D.sup fun P => (1 - P.v121985 (a P.v901826)).toNat, fun P hP => ⟨P.w768506 hC.w477299, ?_⟩,
      fun P hP => ?_⟩
    · by_cases h0 : a P.v901826 = 0
      · exact Or.inl h0
      · right
        beta_reduce
        have : (1 - P.v121985 (a P.v901826)).toNat ≤ D.sup fun P => (1 - P.v121985 (a P.v901826)).toNat :=
          Finset.le_sup (f := fun P : w877358 k F => (1 - P.v121985 (a P.v901826)).toNat) hP
        omega
    · simp only [D, Finset.mem_union, not_or] at hP
      obtain ⟨⟨hK0, hx⟩, hax⟩ := hP
      have hKP : X.K P = 0 := by simpa using hK0
      have hx0 := w512847 _ _ hx
      have w859836 := w512847 _ _ hax
      obtain ⟨t, htd⟩ : ∃ t, t = X.x - algebraMap k F (P.val X.x) := ⟨_, rfl⟩
      have w038255 : P.v494659 1 t := htd ▸ P.w086193 hC.w701526 hx0
      have w378312 : X.D t = 1 := by rw [htd, map_sub, X.hD, X.D.map_algebraMap, sub_zero]
      have w846707 : t ≠ 0 := by intro h; rw [h, X.D.map_zero] at w378312; exact zero_ne_one w378312
      have hz := P.w768506 hC.w477299
      obtain ⟨c1, c2, w915672, w905775, w383179, w550517, w548892, w421463, w858088, w564439⟩ := co k F X P P.v901826 hz
      obtain ⟨hDz, w845572⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
      have hm : P.v121985 t = 1 := by
        have w112245 : P.v494659 (P.v121985 t - 1) (X.D t / X.D P.v901826) := by
          rw [w383179]; intro l hl; rw [w550517, w710134 P _ (show l + 1 < P.v121985 t by omega), mul_zero]
        rw [w378312, P.w428718 (one_div_ne_zero hDz), one_div, P.w926864 hM hDz] at w112245
        have := (P.w428718 w846707).mp w038255
        omega
      have hat : a t ∈ P.R := by
        rw [hC.w130204 k F P]
        have : a t = a X.x - algebraMap k F (d (P.val X.x)) := by rw [htd, map_sub, ha]
        rw [this]; exact P.w305260 hM hA w859836 (P.w133803 hC.w041664 _)
      have hpres := ((hC.w078483 k F P t a d hm ha).1).mpr hat
      rw [← hC.w130204 k F P]
      exact hpres _ ((hC.w130204 k F P _).mpr (Or.inr (by rw [hz]; norm_num)))
  obtain ⟨c1, c2, w915672, w905775, w383179, w550517, w548892, w421463, w858088, w564439⟩ := co k F X P z hz
  obtain ⟨hDz, hK⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
  have w285968 := ((la k F X).2.2.2 d a ha).2
  have shift : ∀ N : ℕ, P.v494659 (1 - N) (a z) → ∀ i h, P.v494659 i h → P.v494659 (i - N) (a h) := by
    intro N hN i h hh
    rw [w383179]; intro l hl
    rw [(hC.w078483 k F P z a d hz ha).2 h l, (w383179 i h).mp hh l (by omega), map_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj' : j < 1 - N
    · rw [(w383179 _ _).mp hN j hj', zero_mul, zero_mul]
    · rw [(w383179 i h).mp hh (l - j + 1) (by omega), mul_zero]
  have w556562 : ∀ n h, v056009 X n a h = X.D z ^ n * a (h / X.D z ^ n) + n * (X.D (a z) / X.D z) * h := by
    intro n h
    have e := w285968 n z h hDz
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have h1 : v056009 X n a h = X.D z ^ n * (v056009 X n a h / X.D z ^ n) := by field_simp
    have e2 : X.D z ^ n * (h / X.D z ^ n) = h := by field_simp
    rw [h1, e, mul_add, mul_left_comm, e2]
  have w416062 : ∀ n : ℤ, P.v494659 (-(n * X.K P)) (X.D z ^ n) := fun n =>
    Or.inr (le_of_eq (by rw [P.w674486 hM hDz, hK]; ring))
  refine ⟨fun N hN i h hh => ⟨shift N hN i h hh, fun n => ?_⟩, fun h0 h => ⟨fun hh => ?_, fun n hh => ?_⟩, ?_, ?_⟩
  · have w441784 : P.v494659 (-N) (X.D (a z) / X.D z) := by
      rw [w383179]; intro l hl; rw [w550517, (w383179 _ _).mp hN _ (by omega), mul_zero]
    have hg : P.v494659 (i + n * X.K P) (h / X.D z ^ n) := (w858088 n (i + n * X.K P) h).mp (by simpa using hh)
    have t1 := P.w058150 hM (w416062 n) (shift N hN _ _ hg)
    have t2 := P.w058150 hM (P.w058150 hM (w878339 hC P n) w441784) hh
    rw [w556562]
    exact hA k F P _ _ _ (P.w826404 (by omega) t1) (P.w826404 (by omega) t2)
  · have hp := ((hC.w078483 k F P z a d hz ha).1).mpr ((hC.w130204 k F P _).mpr h0)
    exact (hC.w130204 k F P _).mp (hp h ((hC.w130204 k F P _).mpr hh))
  · have hp := ((hC.w078483 k F P z a d hz ha).1).mpr ((hC.w130204 k F P _).mpr h0)
    have w441784 : P.v494659 0 (X.D (a z) / X.D z) := by
      rw [w383179]; intro l hl; rw [w550517]
      by_cases h1 : l + 1 < 0
      · rw [(w383179 _ _).mp h0 _ h1, mul_zero]
      · have : l + 1 = 0 := by omega
        rw [this]; simp
    have hg : P.v494659 0 (h / X.D z ^ n) := (w858088 n 0 h).mp (by simpa using hh)
    have w535100 : P.v494659 0 (a (h / X.D z ^ n)) := (hC.w130204 k F P _).mp (hp _ ((hC.w130204 k F P _).mpr hg))
    have := (w858088 n 0 (v056009 X n a h)).mpr (by
      rw [w285968 n z h hDz]
      exact hA k F P 0 _ _ w535100 (by simpa using P.w058150 hM (P.w058150 hM (w878339 hC P n) w441784) hg))
    simpa using this
  · intro z' hz'
    obtain ⟨w437432, hK'⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz'
    let a' : Derivation ℤ F F := a - v048733 X (a z / X.D z)
    have hl' : ∀ c : k, a' (algebraMap k F c) = algebraMap k F (d c) := fun c => by
      simp only [a', Derivation.sub_apply, w573381, X.D.map_algebraMap, mul_zero, sub_zero]; exact ha c
    have w766504 : a' z = 0 := by simp only [a', Derivation.sub_apply, w573381]; field_simp; ring
    have hp := ((hC.w078483 k F P z a' d hz hl').1).mpr (by rw [w766504]; exact P.R.zero_mem)
    have h1 : P.v494659 0 (a' z') := (hC.w130204 k F P _).mp (hp _ ((hC.w130204 k F P _).mpr (Or.inr (by rw [hz']; norm_num))))
    have h2 : P.v494659 (X.K P) (X.D z')⁻¹ := Or.inr (le_of_eq (by rw [P.w926864 hM w437432, hK']))
    have e : a z' / X.D z' - a z / X.D z = a' z' * (X.D z')⁻¹ := by
      simp only [a', Derivation.sub_apply, w573381]; field_simp
    rw [e]; simpa using P.w058150 hM h1 h2
  · intro n j l
    have z0 : z ≠ 0 := by rintro rfl; rw [P.v511322] at hz; exact absurd hz (by norm_num)
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have e1 : v056009 X n a (z ^ l * X.D z ^ n) / X.D z ^ n =
        (l : k) • (z ^ (l - 1) * a z) + (n : k) • (z ^ l * (X.D (a z) / X.D z)) := by
      rw [w285968 n z _ hDz, mul_div_cancel_right₀ _ hw, w682819 a z0 l, zpow_sub_one₀ z0]
      simp only [Algebra.smul_def, map_intCast]
      field_simp
    unfold v325187
    rw [e1, c1, c2, c2, w915672, w915672, w550517]
    have e2 : j - (l - 1) = j - l + 1 := by ring
    rw [e2]
    push_cast
    ring
