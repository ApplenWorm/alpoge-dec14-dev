import P.M39056
import P.M22665
import P.M39482

namespace w403962.w732699

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
section

def w042447 (n : Type) (m : ℕ) : AddSubgroup (w882018 n) :=
  (w429632 n).comap (nsmulAddMonoidHom m)

omit [Fintype n] [DecidableEq n] in
theorem w461145 {m m' : ℕ} (h : m ∣ m') :
    w042447 n m ≤ w042447 n m' := fun a ha => by
  obtain ⟨c, rfl⟩ := h
  change (m * c) • a ∈ w429632 n
  rw [mul_comm, mul_smul]
  exact (w429632 n).nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem w800816 {m r : ℕ} (hr : r ≠ 0) {a : w882018 n}
    (h : a ∈ w042447 n m) : (r : ℚ)⁻¹ • a ∈ w042447 n (m * r) := by
  change (m * r) • _ ∈ w429632 n
  rwa [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ (Nat.cast_ne_zero.2 hr)]

omit [DecidableEq n] in
theorem w559611 {m : ℕ} (hm : m ≠ 0) :
    ∃ F : Set (w882018 n), F.Finite ∧ ∀ a ∈ w042447 n m, ∃ t ∈ F,
      a - t ∈ w429632 n := by
  let A : Set ℚ := (fun k : ℤ => (k : ℚ) / m) '' Set.Ico 0 m
  have hA : A.Finite := (Set.finite_Ico _ _).image _
  have m0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have k : ∀ x : ℚ, m • x ∈ AddSubgroup.zmultiples (1 : ℚ) →
      ∃ t ∈ A, x - t ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x ⟨z, hz⟩
    refine ⟨_, ⟨z % m, ⟨Int.emod_nonneg _ m0, Int.emod_lt_of_pos _ (by omega)⟩, rfl⟩, z / m, ?_⟩
    have := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv z m)
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz ⊢
    have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    field_simp
    linear_combination this + hz
  refine ⟨_, (Set.Finite.pi' fun _ : n => hA).prod (Set.Finite.pi' fun _ : n => hA), fun a ha => ?_⟩
  choose t t1 t2 using fun i => k _ (ha.1 i trivial)
  choose s s1 s2 using fun i => k _ (ha.2 i trivial)
  exact ⟨(t, s), ⟨t1, s1⟩, fun i _ => t2 i, fun i _ => s2 i⟩

omit [DecidableEq n] in
theorem w483125 {m : ℕ} (hm : m ≠ 0) {g : w882018 n →
    ℝ} (hg : ∀ a, ∀ l ∈ w429632 n, g (a + l) = g a) :
    ∃ a ∈ w042447 n m, ∀ a' ∈ w042447 n m, g a' ≤ g a := by
  obtain ⟨F, f1, f2⟩ := w559611 (n := n) hm
  have : (g '' w042447 n m).Finite := (f1.image g).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, t1, t2⟩ := f2 a ha
    exact ⟨t, t1, by rw [← hg t _ t2, add_sub_cancel]⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this ⟨_, 0, zero_mem _, rfl⟩
  exact ⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩

theorem w344705 {A : Type} {ρ m M : ℝ} (hρ : 1 < ρ) (hm : 0 < m)
    {S : Set A} (hS : S.Nonempty)
    {g : A → ℝ} (h : ∀ a ∈ S, m ≤ g a ∧ g a ≤ M ∧ (g a = 0 ∨ ∃ z : ℤ, g a = ρ ^ z)) :
    (∃ a ∈ S, ∀ a' ∈ S, g a' ≤ g a) ∧ ∃ a ∈ S, ∀ a' ∈ S, g a ≤ g a' := by
  obtain ⟨z₁, h₁, -⟩ := exists_mem_Ico_zpow hm hρ
  obtain ⟨z₂, -, h₂⟩ := exists_mem_Ico_zpow (hm.trans_le (le_max_left m M)) hρ
  have : (g '' S).Finite := ((Set.finite_Icc z₁ (z₂ + 1)).image (ρ ^ ·)).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w456038, w475049, w303567 | ⟨z, w303567⟩⟩ := h a ha
    · linarith
    · rw [w303567] at w456038 w475049
      exact ⟨z, ⟨(zpow_le_zpow_iff_right₀ hρ).1 (h₁.trans w456038), (zpow_le_zpow_iff_right₀ hρ).1
        (w475049.trans ((le_max_right m M).trans h₂.le))⟩, w303567.symm⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this (hS.image g)
  obtain ⟨_, ⟨b, hb, rfl⟩, k'⟩ := Set.exists_min_image _ id this (hS.image g)
  exact ⟨⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩, b, hb, fun a' h => k' _ ⟨a', h, rfl⟩⟩

omit [DecidableEq n] in
theorem w965755 {q : ℕ} {f : w882018 n → ℝ} (w085608 : ∀ a,
    0 ≤ f a) (f1 : ∀ a, f (-a) = f a)
    (f2 : ∀ a, ∀ l ∈ w429632 n, f (a + l) = f a)
    (w588463 : ∀ z c s, s = ((q + 2 : ℕ) : ℚ)⁻¹ • (z + (2 * q + 3) • c) →
      ∃ β ∈ w042447 n (q + 2),
      f z * f c ^ (2 * q + 3) ≤ f (z - s + β) * f (c - s + β) ^ (2 * q + 3))
    (w678882 : ∀ a b c s, s = b + ((q + 2 : ℕ) : ℚ)⁻¹ • q • c → ∃ β ∈ w042447 n (q + 2),
      f a * (f a * (f b ^ (q + 2) * f c ^ q)) ≤
        f (a - s + β) * (f (-a - s + β) * (f (b - s + β) ^ (q + 2) * f (c - s + β) ^ q)))
    {j : ℕ} {C : ℝ} (hl : ∀ a, ∀ b ∈ w042447 n ((q + 2) ^ (j + 1)),
      ∃ b' ∈ w042447 n ((q + 2) ^ j), 0 < f (a + b') ∧ f (a + b) ≤ C * f (a + b'))
    {N : ℕ} (hN : N ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    (w573381 : ∀ i, ∀ a ∈ w042447 n (N * (q + 2) ^ i), f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z) :
    ∃ M, 0 < M ∧ ∀ a ∈ w042447 n N, (∀ b ∈ w042447 n (q + 2), f (a + b) ≤ M) ∧
      ∃ b ∈ w042447 n (q + 2), f (a + b) = M := by
  set r := q + 2 with hr
  have w575353 : r ≠ 0 := by omega
  have w039537 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w575353
  have p0 : ∀ i, r ^ i ≠ 0 := fun i => pow_ne_zero i w575353
  let W : ℕ → AddSubgroup (w882018 n) := fun i => w042447 n (N * r ^ i)
  have w310518 : Monotone W :=
    fun i i' h => w461145 (mul_dvd_mul_left N (pow_dvd_pow r h))
  have w380013 : ∀ {i i'}, i ≤ i' → w042447 n (r ^ i) ≤ W i' := fun h =>
    w461145 ((pow_dvd_pow r h).mul_left N)
  have L1 : ∀ i, w042447 n r ≤ w042447 n (r ^ (i + 1)) :=
    fun i => w461145 (dvd_pow_self r i.succ_ne_zero)
  have w449706 : ∀ {i a}, a ∈ w042447 n (r ^ i) →
    (r : ℚ)⁻¹ • a ∈ w042447 n (r ^ (i + 1)) := fun h => w800816 w575353 h
  let V := ⨆ i, W i
  have w915289 : ∀ {a}, a ∈ V ↔ ∃ i, a ∈ W i := AddSubgroup.mem_iSup_of_directed w310518.directed_le
  have w249175 : ∀ {i}, w042447 n (r ^ i) ≤ V := fun {i} => (w380013 le_rfl).trans (le_iSup W i)
  have w530103 : w042447 n r ≤ V := (L1 0).trans w249175
  have w071100 : ∀ {a}, a ∈ V → (r : ℚ)⁻¹ • a ∈ V := fun h => by
    obtain ⟨i, hi⟩ := w915289.1 h
    exact w915289.2 ⟨i + 1, by
      simpa only [W, pow_succ, mul_assoc] using w800816 w575353 hi⟩
  have w098763 : ∀ a ∈ V, f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z := fun a h => (w915289.1 h).elim fun i => w573381 i a
  choose B w971503 w643057 using fun i a => w483125 (p0 i) (g := fun b =>
    f (a + b))
    fun b l hl => by rw [← add_assoc, f2 _ l hl]
  let φ : ℕ → w882018 n → ℝ := fun i a => f (a + B i a)
  have w169351 : ∀ a b, ∀ l ∈ w429632 n, f (a + l + b) = f (a + b) := fun a b l hl => by
    rw [add_right_comm, f2 _ l hl]
  have w864767 : ∀ i a, ∀ l ∈ w429632 n, φ i (a + l) = φ i a := fun i a l hl => le_antisymm
    ((w169351 a _ l hl).trans_le (w643057 i a _ (w971503 i _)))
    ((w169351 a _ l hl).symm.trans_le (w643057 i (a + l) _ (w971503 i a)))
  obtain ⟨c₀, c1, c2, -⟩ := hl 0 0 (zero_mem _)
  rw [zero_add] at c2
  have up : ∃ K, ∀ a ∈ V, f a ≤ K := by
    refine ⟨max 1 (φ (j + 1) 0 ^ (q + 3) / f c₀ ^ q), fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := w915289.1 h
    obtain ⟨a, a1, a2⟩ :=
      w483125 (mul_ne_zero hN (p0 (i + j + 1))) f2
    refine (a2 a' (w310518 (by omega) hi)).trans (le_max_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_))
    replace h1 := (not_le.1 h1).le
    obtain ⟨β, w747348, w583709⟩ := w678882 a a c₀ _ rfl
    have t1 := w449706 (nsmul_mem c1 q)
    generalize (r : ℚ)⁻¹ • q • c₀ = t at t1 w583709
    have t2 : t ∈ W (i + j + 1) := w380013 (by omega) t1
    have w462446 : β ∈ W (i + j + 1) := w380013 (by omega) (L1 j w747348)
    have e1 : f (a - (a + t) + β) ≤ φ (j + 1) 0 := by
      convert w643057 (j + 1) 0 _ (sub_mem (L1 j w747348) t1) using 2
      abel
    have e2 := a2 _ (add_mem (sub_mem (neg_mem a1) (add_mem a1 t2)) w462446)
    have w694113 := a2 _ (add_mem (sub_mem (w380013 (by omega) c1) (add_mem a1 t2)) w462446)
    have w033666 : f a ^ (q + 1) * (f a ^ 3 * f c₀ ^ q) ≤ f a ^ (q + 1) * φ (j + 1) 0 ^ (q + 3) := by
      calc _ = f a * (f a * (f a ^ r * f c₀ ^ q)) := by rw [hr]; ring
        _ ≤ φ (j + 1) 0 * (f a * (φ (j + 1) 0 ^ r * f a ^ q)) := w583709.trans (mul_le_mul e1
          (mul_le_mul e2 (mul_le_mul (pow_le_pow_left₀ (w085608 _) e1 _) (pow_le_pow_left₀ (w085608 _) w694113 _)
            (pow_nonneg (w085608 _) _) (pow_nonneg (w085608 _) _)) (mul_nonneg (pow_nonneg (w085608 _) _)
              (pow_nonneg (w085608 _) _)) (w085608 _)) (mul_nonneg (w085608 _) (mul_nonneg (pow_nonneg (w085608 _) _)
                (pow_nonneg (w085608 _) _))) (w085608 _))
        _ = _ := by rw [hr]; ring
    rw [le_div_iff₀ (pow_pos c2 q)]
    refine le_trans ?_ (le_of_mul_le_mul_left w033666 (pow_pos (by linarith) _))
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 three_ne_zero) (pow_pos c2 q).le
  obtain ⟨K, hK⟩ := up
  obtain ⟨⟨c, ⟨w246706, w915672⟩, w905775⟩, -⟩ :=
    w344705 hρ c2 (S := {a | a ∈ V ∧ f c₀ ≤ f a})
    ⟨c₀, w249175 c1, le_rfl⟩ fun a h => ⟨h.2, hK a h.1, w098763 a h.1⟩
  have M0 : 0 < f c := c2.trans_le w915672
  have hM : ∀ a ∈ V, f a ≤ f c := fun a h =>
    (le_total (f c₀) (f a)).elim (fun k => w905775 a ⟨h, k⟩) fun k => k.trans w915672
  have I : ∀ i, ∀ a ∈ V, ∀ y ∈ V, φ i (r • (y - a) - (2 * q + 3) • y) * f y ^ (2 * q + 3) ≤
      f c * φ (i + 1) a ^ (2 * q + 3) := fun i a ha y hy => by
    have w170666 : r • (y - a) - (2 * q + 3) • y ∈ V :=
      sub_mem (nsmul_mem (sub_mem hy ha) _) (nsmul_mem hy _)
    have x1 := w971503 i (r • (y - a) - (2 * q + 3) • y)
    obtain ⟨β, w747348, w583709⟩ := w588463 (r • (y - a) - (2 * q + 3) • y + B i (r • (y - a) - (2 * q + 3) • y)) y
      (y - a + (r : ℚ)⁻¹ • B i (r • (y - a) - (2 * q + 3) • y)) (by
        rw [add_right_comm, sub_add_cancel, smul_add, ← Nat.cast_smul_eq_nsmul ℚ r,
          inv_smul_smul₀ w039537])
    refine w583709.trans (mul_le_mul (hM _ (add_mem (sub_mem (add_mem w170666 (w249175 x1))
      (add_mem (sub_mem hy ha) (w249175 (w449706 x1)))) (w530103 w747348))) (pow_le_pow_left₀ (w085608 _) ?_ _)
      (pow_nonneg (w085608 _) _) M0.le)
    exact (congrArg f (by abel)).trans_le (w643057 (i + 1) a _ (sub_mem (L1 i w747348) (w449706 x1)))
  have w425015 : ∀ a, 0 < φ j a := fun a => by
    obtain ⟨b, w456038, w475049, -⟩ := hl a 0 (zero_mem _)
    exact w475049.trans_le (w643057 j a b w456038)
  have w288741 : ∀ a, φ (j + 1) a ≤ max C 1 * φ j a := fun a => by
    obtain ⟨b, w456038, w475049, w303567⟩ := hl a _ (w971503 (j + 1) a)
    exact w303567.trans (mul_le_mul (le_max_left _ _) (w643057 j a b w456038) w475049.le (by positivity))
  have lo : ∃ m, 0 < m ∧ ∀ a ∈ V, m ≤ φ j a := by
    refine ⟨min 1 (f c₀ ^ (2 * q + 3) / (f c * max C 1 ^ (2 * q + 3))), by positivity,
      fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := w915289.1 h
    obtain ⟨a, a1, a2⟩ :=
      w483125 (mul_ne_zero hN (p0 (i + j))) (g := fun a =>
      -φ j a)
      fun a l hl => by rw [w864767 j a l hl]
    simp only [neg_le_neg_iff] at a2
    refine le_trans (min_le_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_)) (a2 a' (w310518 (by omega) hi))
    replace h1 := (not_le.1 h1).le
    have w383179 : c₀ ∈ W (i + j) := w380013 (by omega) c1
    have e1 := a2 _ (sub_mem (nsmul_mem (sub_mem w383179 a1) r) (nsmul_mem w383179 (2 * q + 3)))
    have e2 := I j a (le_iSup W _ a1) c₀ (w249175 c1)
    have w694113 := w425015 a
    have w033666 : φ j a * f c₀ ^ (2 * q + 3) ≤
        φ j a * (φ j a ^ (2 * q + 2) * (f c * max C 1 ^ (2 * q + 3))) :=
      calc _ ≤ _ := mul_le_mul_of_nonneg_right e1 (pow_pos c2 _).le
        _ ≤ _ := e2
        _ ≤ f c * (max C 1 * φ j a) ^ (2 * q + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w085608 _) (w288741 a) _) M0.le
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    exact (le_of_mul_le_mul_left w033666 w694113).trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one w694113.le h1 (by omega)) (by positivity))
  obtain ⟨m, m0, hm⟩ := lo
  have val : ∀ i, ∀ a ∈ V, m ≤ φ (j + i) a ∧ φ (j + i) a ≤ f c ∧
      (φ (j + i) a = 0 ∨ ∃ z : ℤ, φ (j + i) a = ρ ^ z) := fun i a h =>
    ⟨(hm a h).trans (w643057 _ a _ (w461145 (pow_dvd_pow r (by omega)) (w971503 j a))),
      hM _ (add_mem h (w249175 (w971503 _ _))), w098763 _ (add_mem h (w249175 (w971503 _ _)))⟩
  choose u u1 w780697 using fun i =>
    (w344705 hρ m0 (S := (V : Set (w882018 n))) ⟨0,
      V.zero_mem⟩ (val i)).2
  obtain ⟨⟨i, -, hi⟩, -⟩ := w344705 hρ m0 (S := Set.univ) ⟨0, trivial⟩
    (g := fun i => φ (j + i) (u i)) fun i _ => val i _ (u1 i)
  have top : ∀ a ∈ V, ∃ x ∈ w042447 n (r ^ (j + (i + 1))), f (a + x) = f c := fun a h => by
    refine ⟨_, w971503 _ a, le_antisymm (val (i + 1) a h).2.1 (le_trans ?_ (w780697 (i + 1) a h))⟩
    have e1 := I (j + i) _ (u1 (i + 1)) c w246706
    have e2 := (hi (i + 1) trivial).trans (w780697 i _ (sub_mem (nsmul_mem (sub_mem w246706 (u1 (i + 1))) r)
      (nsmul_mem w246706 (2 * q + 3))))
    have w694113 := m0.trans_le (val (i + 1) _ (u1 (i + 1))).1
    have w033666 := (mul_le_mul_of_nonneg_right e2 (pow_pos M0 (2 * q + 3)).le).trans e1
    change _ ≤ f c * φ (j + (i + 1)) _ ^ _ at w033666
    generalize φ (j + (i + 1)) (u (i + 1)) = μ at w694113 w033666
    refine le_of_pow_le_pow_left₀ (n := 2 * q + 2) (by omega) w694113.le
      (le_of_mul_le_mul_left ?_ (mul_pos w694113 M0))
    exact (by ring : _ = _).trans_le (w033666.trans_eq (by ring))
  have tV := w071100 (nsmul_mem w246706 q)
  have step : ∀ a ∈ V, ∀ b ∈ V, f a = f c → f b = f c →
      ∃ β ∈ w042447 n r, f (a - (b + (r : ℚ)⁻¹ • q • c) + β) = f c :=
        fun a ha b hb e e' => by
    obtain ⟨β, w747348, w583709⟩ := w678882 a b c _ rfl
    have k : ∀ x ∈ V, f (x - (b + (r : ℚ)⁻¹ • q • c) + β) ≤ f c := fun x hx =>
      hM _ (add_mem (sub_mem hx (add_mem hb tV)) (w530103 w747348))
    refine ⟨β, w747348, le_antisymm (k a ha) (le_of_mul_le_mul_right (a := f c * (f c ^ r * f c ^ q))
      ?_ (by positivity))⟩
    rw [e, e'] at w583709
    refine w583709.trans (mul_le_mul_of_nonneg_left (mul_le_mul (k _ (neg_mem ha)) (mul_le_mul
      (pow_le_pow_left₀ (w085608 _) (k b hb) _) (pow_le_pow_left₀ (w085608 _) (k c w246706) _)
      (pow_nonneg (w085608 _) _) (by positivity)) (mul_nonneg (pow_nonneg (w085608 _) _)
        (pow_nonneg (w085608 _) _)) M0.le) (w085608 _))
  generalize (r : ℚ)⁻¹ • q • c = t at tV step
  let H : w882018 n → Prop := fun a => a ∈ V ∧ ∃ β ∈ w042447 n r, f (a + t + β) = f c
  have Ha : ∀ a b, H a → H b → H (a + b) := by
    rintro a b ⟨a1, α, a2, a3⟩ ⟨w747348, β, w583709, w462446⟩
    obtain ⟨γ, g1, g2⟩ := step _ (add_mem (add_mem a1 tV) (w530103 a2)) _
      (neg_mem (add_mem (add_mem w747348 tV) (w530103 w583709))) a3 ((f1 _).trans w462446)
    refine ⟨add_mem a1 w747348, α + β + γ, add_mem (add_mem a2 w583709) g1, ?_⟩
    convert g2 using 2
    abel
  have Hn : ∀ a k, H a → H ((k + 1) • a) := fun a k h => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [succ_nsmul]; exact Ha _ _ ih h
  have all : ∀ a ∈ V, H a := fun a h => by
    have : ∀ k, ∃ a' ∈ V, r ^ k • a' = a := fun k => by
      induction k with
      | zero => exact ⟨a, h, by simp⟩
      | succ k ih =>
        obtain ⟨a', w456038, w475049⟩ := ih
        exact ⟨_, w071100 w456038, by
          rw [pow_succ, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ w039537, w475049]⟩
    obtain ⟨a', w456038, w475049⟩ := this (j + (i + 1))
    obtain ⟨x, x1, w838305⟩ := top _ (add_mem w456038 tV)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (p0 (j + (i + 1)))
    obtain ⟨-, β, w747348, w583709⟩ := Hn (a' + x) k ⟨add_mem w456038 (w249175 x1), 0, zero_mem _, by
      rw [add_zero, add_right_comm, w838305]⟩
    rw [← Nat.succ_eq_add_one, ← hk, smul_add, w475049, add_right_comm a, add_right_comm _ _ β,
      f2 _ (_ • x) x1] at w583709
    exact ⟨h, β, w747348, w583709⟩
  refine ⟨f c, M0, fun a ha => ?_⟩
  have w828161 : a ∈ V := w915289.2 ⟨0, by simpa [W] using ha⟩
  obtain ⟨-, β, w747348, w583709⟩ := all _ (sub_mem w828161 tV)
  exact ⟨fun b hb => hM _ (add_mem w828161 (w530103 hb)), β, w747348, by rwa [sub_add_cancel] at w583709⟩

variable {k : Type} [NormedField k] {r : ℕ} {e : ℚ → k} {θ : w882018 n → k}

theorem w371296 (h : w282979 r e θ) (s : ℚ) : ‖e s‖ = 1 := by
  have e1 : ‖e 1‖ = 1 := by simp [h.one]
  have e0 : ‖e 0‖ = 1 := by
    have := congrArg norm (h.add 1 0)
    rwa [add_zero, norm_mul, e1, one_mul, eq_comm] at this
  have p : ∀ (m : ℕ) t, ‖e (m * t)‖ = ‖e t‖ ^ m := fun m t => by
    induction m with
    | zero => simpa using e0
    | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, norm_mul, ih, pow_succ]
  have z : ∀ m : ℕ, ‖e m‖ = 1 := fun m => by simpa [e1] using p m 1
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) s.den_ne_zero, ← p, mul_comm, Rat.mul_den_eq_num]
  obtain ⟨m, k | k⟩ := s.num.eq_nat_or_neg <;> rw [k]
  · exact z m
  · have := congrArg norm (h.add (-m) m)
    rw [neg_add_cancel, norm_mul, z, e0, mul_one] at this
    simpa using this.symm

theorem w882883 [IsUltrametricDist k] (h : w282979 r e θ)
    (hr : r ≠ 0) (h₁ : ‖(r : k)‖ = 1) {ι : Type}
    [Fintype ι] (hι : Fintype.card ι = 2 * r) (v : ι → w882018 n) :
    ∃ β ∈ w042447 n r, ∏ i, ‖θ (v i)‖ ≤ ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + β)‖ := by
  have w039537 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have : NeZero r := ⟨hr⟩
  let σ := (Fintype.equivFinOfCardEq hι).symm
  obtain ⟨c, hc⟩ := h.w833144
  have e1 := congrArg norm (hc fun i => v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j)
  have e2 : ∑ i, (v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j) = -∑ j, v j := by
    rw [Finset.sum_sub_distrib, σ.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ w039537, two_smul]
    abel
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : v892385 n r =>
    ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + w560311 b)‖
  refine ⟨w560311 b, ⟨fun i _ => ⟨(b.1 i : ℕ), ?_⟩, fun i _ => ⟨(b.2 i : ℕ), ?_⟩⟩, ?_⟩
  · simp [w560311, mul_div_cancel₀ _ w039537]
  · simp [w560311, mul_div_cancel₀ _ w039537]
  simp only [e2, smul_neg, sub_neg_eq_add, sub_add_cancel, norm_mul, norm_pow, h₁, one_pow, one_mul,
    norm_prod] at e1
  rw [← σ.prod_comp, e1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b' _ => ?_
  rw [norm_mul, w371296 h, one_mul, norm_prod]
  exact (σ.prod_comp fun i => ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + w560311 b')‖).trans_le
    (hb b')

end

theorem w282979.w867175 {k : Type} [NormedField k]
    [IsUltrametricDist k] {r : ℕ} {e : ℚ → k}
    {θ : w882018 n → k} (h : w282979 r e θ) (hr : 2 ≤ r) (h₁ : ‖(r : k)‖ = 1)
      (h₂ : w187940 r θ)
    (h₃ : ∀ N : ℕ, N ≠ 0 → ∃ ρ : ℝ, 1 < ρ ∧ ∀ a j, (N * r ^ j) • a ∈ w429632 n →
      θ a = 0 ∨ ∃ z : ℤ, ‖θ a‖ = ρ ^ z) :
    ∃ a₀, θ a₀ ≠ 0 ∧ ∀ a, ‖θ a‖ ≤ ‖θ a₀‖ ∧ ∃ b, r • b ∈ w429632 n ∧
      ‖θ (a + b)‖ = ‖θ a₀‖ := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨j, C, hl⟩ := h₂
  have w039537 : ((q + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have f2 : ∀ a, ∀ l ∈ w429632 n, ‖θ (a + l)‖ = ‖θ a‖ := fun a l hl => by
    rw [h.w443008 a l hl, norm_mul, w371296 h, one_mul]
  have key : ∀ N : ℕ, N ≠ 0 → ∃ M, 0 < M ∧ ∀ a ∈ w042447 n N,
    (∀ b ∈ w042447 n (q + 2), ‖θ (a + b)‖ ≤ M) ∧
      ∃ b ∈ w042447 n (q + 2), ‖θ (a + b)‖ = M := fun N hN => by
    obtain ⟨ρ, hρ, w573381⟩ := h₃ N hN
    refine w965755 (f := fun a => ‖θ a‖) (fun _ =>
      norm_nonneg _) (fun a => by rw [h.even]) f2 ?_ ?_
      (j := j) (C := C) (fun a b hb => (hl a b hb).imp fun _ k =>
        ⟨k.1, norm_pos_iff.2 k.2.1, k.2.2⟩) hN hρ
      fun i a ha => (w573381 a i ha).imp_left norm_eq_zero.2
    · rintro z c _ rfl
      simpa only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        w882883 h (by omega) h₁ (ι := Option (Fin (2 * q + 3))) (by
          simp; ring) fun o => o.elim z fun _ => c
    · rintro a b c _ rfl
      have := w882883 h (by
        omega) h₁ (ι := Option (Option (Fin (q + 2) ⊕ Fin q))) (by simp; ring)
        fun o => o.elim a fun o => o.elim (-a) (Sum.elim (fun _ => b) fun _ => c)
      simp only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum_type,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h.even, add_neg_cancel_left] at this
      rwa [smul_add, ← Nat.cast_smul_eq_nsmul ℚ (q + 2), inv_smul_smul₀ w039537] at this
  obtain ⟨M, M0, hM⟩ := key 1 one_ne_zero
  obtain ⟨w456038, a₀, w475049, w303567⟩ := hM 0 (zero_mem _)
  simp only [zero_add] at w456038 w303567
  refine ⟨a₀, norm_pos_iff.1 (w303567 ▸ M0), fun a => ?_⟩
  obtain ⟨N, hN, ha⟩ : ∃ N : ℕ, N ≠ 0 ∧ a ∈ w042447 n N := by
    have : ∀ (x : ℚ) (N : ℕ), x.den ∣ N → N • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
      rintro x _ ⟨c, rfl⟩
      exact ⟨c * x.num, by simp [← Rat.mul_den_eq_num]; ring⟩
    exact ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _), fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)⟩
  obtain ⟨M', -, hM'⟩ := key N hN
  obtain ⟨w824431, b, w353047, w629055⟩ := hM' 0 (zero_mem _)
  simp only [zero_add] at w824431 w629055
  obtain rfl : M' = ‖θ a₀‖ := le_antisymm (w629055 ▸ w303567 ▸ w456038 b w353047) (w824431 _ w475049)
  exact ⟨by simpa using (hM' a ha).1 0 (zero_mem _), (hM' a ha).2⟩

end w403962.w732699

section

open w403962.v227629
namespace w403962.w732699

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : w982096} [NumberField M] {E : ℚ →
    w456366} {θ : w882018 n → w456366}
  {Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n)} {e : w456366 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (w882018 n)} {R : Finset (w882018 n)} {F : w340506 n → ℂ}

def w913578 (Φ : w558530 M →* AddMonoid.End (w882018 n ⧸ w429632 n))
    (g : w558530 M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem w620900 (h : w822855 E θ Φ) (g : w558530 M) {N : ℕ}
    (hN : N ≠ 0) : ∃ U, w765458 E θ g.1 N U ∧
    (∀ a : w882018 n, N • a ∈ w429632 n → Φ g a = U a) ∧
      ∀ A, A ∣ N → w913578 Φ g A → ∀ a, A • a ∈ w429632 n →
        U a - a ∈ w429632 n := by
  obtain ⟨U, u1, w780697⟩ := h.law g N hN
  refine ⟨U, u1, w780697, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← w780697 a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem w116467 {A B : ℕ} (h : A ∣ B) {a : w882018 n}
    (ha : A • a ∈ w429632 n) : B • a ∈ w429632 n :=
  w461145 h ha

theorem w604087 (h : w822855 E θ Φ) {g : w558530 M} {m : ℕ}
    (hm : m ≠ 0) (f : w913578 Φ g (2 * m ^ 2))
    {a : w882018 n} (ha : m • a ∈ w429632 n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, w991243⟩ := w620900 h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, w223984, y2, w501625⟩ := w149068 (h.w178655 2 le_rfl) hm (w991243 _ dvd_rfl f) ha
  rw [(u1.2 a (w116467 ⟨2 * m, by ring⟩ ha)).1, y2,
    (h.w178655 2 le_rfl).w443008 _ _ w223984, w501625, one_mul]

theorem w114676 {g : w558530 M} {A : ℕ} (hA : A ≠ 0) (h₁ : w913578 Φ g A)
    (h₂ : ∀ j, w913578 Φ g (2 ^ j)) (j : ℕ) : w913578 Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := w137061 (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem w321424 (h : w822855 E θ Φ) {A : ℕ} (hA : A ≠ 0) :
    ∃ (K : w982096) (_ : NumberField K) (le : M ≤ K),
    ∀ g : w558530 K, w913578 Φ (v243971 le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set w456366)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set w456366), ⟨⟩, le_sup_left, fun g =>
    hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem w111487 (h : w822855 E θ Φ)
    (k : w246677 e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : w456366 →+* PadicAlgCl l) (u : ∀ g : w558530 M, w171965 ι 1 g.1 → ∀ j,
      w913578 Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ w429632 n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ w429632 n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, w382937⟩ :=
    (w785827 (h.w178655 2 le_rfl) ι).w867175 le_rfl
    (w024437 h2)
    (w438219 k.sg le_rfl e k.w456816 ι) fun N w314287 => by
      obtain ⟨K, _, le, hK⟩ := w321424 h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, w288486, hρ⟩ := w076701 ι K
      refine ⟨ρ, w288486, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := w877358.w995603 K l ι (θ a) fun g hg =>
        w604087 h (g := v243971 le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact w114676 (by positivity) (hK g) (u _ hg) _) ha
      by_cases w579066 : w = 0
      · left
        simpa [w579066] using hw
      · exact Or.inr (hw ▸ hρ w w579066)
  obtain ⟨b, w747348, w583709⟩ := (w382937 0).2
  rw [zero_add] at w583709
  refine ⟨b, w747348, fun d => z0 (norm_eq_zero.1 (by rw [← w583709, d, map_zero, norm_zero])), ?_⟩
  rwa [w583709]

end w403962.w732699

end
