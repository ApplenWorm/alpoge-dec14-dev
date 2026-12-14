module
public import P.M95805
public import P.M32319
public import P.M07908
public import P.M44134

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v359527.w134787.w377994

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private theorem w489515 {n m : ℕ} {g : w566519} {a : ℕ → ℝ → ℝ≥0} {f : ℝ≥0 → ℝ≥0}
    (hf : Continuous f) (hmono : Monotone f) (h0 : f 0 = 0) (hle : ∀ x, f x ≤ x) (hmn : m ≤ n)
    (ha : w849085 m a) (w350689 : ∀ j μ, a j μ ≤ 1) (hon : g.w616240 a) :
    w849085 m (fun j μ => f (a j μ)) ∧ w849085 n (fun j μ => f (a j μ)) ∧ (∀ j μ, f (a j μ) ≤ 1) ∧
      g.w616240 (fun j μ => f (a j μ)) ∧ ∀ j μ, f (a j μ) ≠ 0 → a j μ ≠ 0 := by
  have hs : w849085 m (fun j μ => f (a j μ)) := by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
    refine ⟨fun j => hf.measurable.comp (hm j), ⟨f B, fun j μ => hmono (hB j μ)⟩,
      fun j μ => hmono (hd j μ), fun j hj => ?_⟩
    funext μ
    simp [hz j hj, h0]
  refine ⟨hs, ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 j (hmn.trans hj)⟩,
    fun j μ => (hle _).trans (w350689 j μ),
    ⟨fun j i hi μ hμ μ' hμ' => congrArg f (hon.1 j i hi μ hμ μ' hμ'),
      fun j μ hμ => by simp only [hon.2 j μ hμ, h0]⟩,
    fun j μ h h' => h (by rw [h', h0])⟩

private theorem w418667 {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  classical
  have hex : ∃ k : ℕ, x ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ k < x := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

private theorem w870366 {q' : ℕ} (hq' : ∃ e' : ℕ, q' = 2 ^ e') {X A : ℝ} (hX : 1 ≤ X)
    (hA : 1 ≤ A) (h : 2 * X * A ≤ q') :
    ∃ d : ℕ, 0 < d ∧ d ∣ q' ∧ X ≤ d ∧ (d : ℝ) * A ≤ q' := by
  obtain ⟨e', rfl⟩ := hq'
  obtain ⟨k, w578897, w053627⟩ := w418667 hX
  push_cast at h
  have w493827 : 2 * X ≤ 2 * X * A := le_mul_of_one_le_right (by linarith) hA
  refine ⟨2 ^ k, by positivity, ?_, by exact_mod_cast w578897, ?_⟩
  · apply Nat.pow_dvd_pow
    have hk : (2 : ℝ) ^ k ≤ 2 ^ e' := by linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk
  · push_cast
    have w671926 : 0 ≤ A := by linarith
    calc (2 : ℝ) ^ k * A ≤ 2 * X * A := mul_le_mul_of_nonneg_right w053627 w671926
      _ ≤ 2 ^ e' := h

private theorem w473782 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have w404670 : 0 ≤ T := le_trans (by positivity) hT
  obtain ⟨x, w099048⟩ : ∃ x : ℝ, x = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← w099048]
  have hx0 : 0 ≤ x := w099048 ▸ Real.rpow_nonneg w404670 _
  have hx : T = x ^ (1000 : ℕ) := by
    rw [w099048, ← Real.rpow_natCast, ← Real.rpow_mul w404670]
    norm_num
  have w501123 : 4 ≤ x := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : x ^ (1000 : ℕ) < 4 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : (4 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (5000 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) 1000).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (h1.trans_le (h2.trans hT)).ne hx.symm
  have h3 : x ^ 2 ≤ x ^ (1000 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 4 * x ≤ x ^ 2 := by nlinarith
  linarith

theorem w352433 (w158879 : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g → w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
      w648824.w841544 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → w849085 m a → (∀ j μ, a j μ ≤ 1) → g.w616240 a →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ 2 * (1 - 1 / sc.T) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.w514595 sc q' a) (J' : w.w514595 sc q' fun m μ => a m μ - 1 / 2),
      w623087 (w145985 (1 / 2) J.tow223076.tow889322) J'.tow223076.tow889322 (w648824.v670591 sc 4) := by
  obtain ⟨cH, hH⟩ := w920300.w648824.w442503
  obtain ⟨cG, hG⟩ := w920300.v476208.w991620 w158879
  refine ⟨cG, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 w158879 ce
  obtain ⟨cc, hcF, w074113, w754179⟩ : ∃ cc : ℕ, cF ≤ cc ∧ cG + cH + 1 ≤ cc ∧ 10 ≤ cc :=
    ⟨max (max cF (cG + cH + 1)) 10, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have w344235 : cG ≤ cc := by omega
  refine ⟨cc, ?_⟩
  intro w sc g hR hW w568790 w889606 he a m hm ha w350689 hon l L w717807 w354342 w054873 q q' _ _ w168195 w724704 w463900 w566351 J J'
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 ≤ sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hW.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w231552 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left w404670 w195375
  have w180309 := w722368 sc
  have w529011 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have w414347 : 0 ≤ sc.Y ^ sc.n := by linarith
  have w194575 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hm)
  have w693152 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w226118 : 0 ≤ Real.log q' := Real.log_nonneg w693152
  have hlq : 0 ≤ Real.log q := Real.log_nonneg w094685
  have w740289 := w473782 w889606.1
  have w142431 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w466332 : Real.log q' ≤ sc.T / 4 := by linarith
  have w670925 : Real.log q ≤ sc.T := by linarith
  have w887119 : Real.log q' ≤ sc.T := by linarith
  have w751109 : (2 : ℝ) ^ m * sc.T ^ cc ≤ q' :=
    calc (2 : ℝ) ^ m * sc.T ^ cc ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ cc :=
          mul_le_mul w194575 (pow_le_pow_left₀ w404670 w231552 cc) (by positivity) w414347
      _ ≤ q' := w566351
  have w957931 : sc.T ^ 10 ≤ (q' : ℝ) :=
    calc sc.T ^ 10 ≤ sc.T ^ cc := pow_le_pow_right₀ w857782 w754179
      _ ≤ (2 : ℝ) ^ m * sc.T ^ cc := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ q' := w751109
  have w402867 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ q' * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ w857782)
    linarith
  have w615964 : ((q * q' : ℕ) : ℝ) = (q : ℝ) * q' := by push_cast; ring
  have w176548 : (q' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by
    rw [w615964]; exact le_mul_of_one_le_left (by linarith) w094685
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * q' : ℕ) : ℝ) := by
    rw [w615964]; exact mul_le_mul_of_nonneg_left w957931 (by linarith)
  have w797581 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [w615964, Real.log_mul (lt_of_lt_of_le one_pos w094685).ne' (lt_of_lt_of_le one_pos w693152).ne']
    linarith
  have w541146 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T := by linarith
  have w922695 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], w849085 sc.n b → g.w616240 b →
      (∀ j μ, b j μ ≤ 1) → (q' : ℝ) ≤ Q → Real.log Q ≤ sc.T → Nonempty (w.w514595 sc Q b) := by
    intro b Q _ hb hbt hb1 hQ w497336
    exact hF w sc g (w451129 hcF hW) ((pow_le_pow_right₀ w813904 hcF).trans w568790) he hR.1.2 b Q hb hbt hb1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 hcF) w414347).trans (w566351.trans hQ)) w497336
  have w115664 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], w849085 m b → (∀ j μ, b j μ ≤ 1) →
      g.w616240 b → (∀ j μ, b j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) →
      (2 : ℝ) ^ m * sc.T ^ cG ≤ Q → Real.log Q ≤ sc.T / 4 →
      ∃ ζ : w920300.w551197 w sc Q b, w920300.w648824.w464626 ζ := by
    intro b Q _ hb hb1 hbt hbw hQ w497336
    exact hG w sc g hR ((pow_le_pow_right₀ w813904 w344235).trans w568790) 2 Nat.prime_two
      (by exact_mod_cast (show (2 : ℝ) ≤ sc.T by linarith)) l L w717807 (by exact_mod_cast w354342) b m hm hb hb1
      hbt hbw Q (by exact_mod_cast hQ) w497336
  have w176902 : w849085 sc.n a := ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (hm.trans hj)⟩
  obtain ⟨w456819, w930557, w653995, w198999, w803358⟩ := w489515 (n := sc.n)
    (f := fun x : ℝ≥0 => min x (1 / 2)) (by fun_prop) (fun x y h => min_le_min_right _ h)
    (min_eq_left zero_le) (fun x => min_le_left _ _) hm ha w350689 hon
  obtain ⟨-, w548232, w766418, w282096, -⟩ := w489515 (n := sc.n)
    (f := fun x : ℝ≥0 => x - 1 / 2) (by fun_prop) (fun x y h => tsub_le_tsub_right h _)
    (zero_tsub _) (fun x => tsub_le_self) hm ha w350689 hon
  have w386766 : ∀ x : ℝ≥0, (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ x := by
    intro x
    calc (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ (1 / 2 : ℝ≥0) * (x + x) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) zero_le
      _ = x := by rw [← two_mul, ← mul_assoc]; norm_num
  obtain ⟨w361087, w660259, w502940, w395941, w890079⟩ := w489515 (n := sc.n)
    (f := fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x (1 / 2))) (by fun_prop)
    (fun x y h => mul_le_mul_of_nonneg_left (add_le_add h (min_le_min_right _ h)) zero_le)
    (by show (1 / 2 : ℝ≥0) * (0 + min 0 (1 / 2)) = 0; rw [min_eq_left zero_le]; simp) w386766
    hm ha w350689 hon
  have w380171 : ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))) =
      fun j μ => (1 / 2 : ℝ≥0) * (a j μ + min (a j μ) (1 / 2)) := rfl
  have hX1 : (1 : ℝ) ≤ 2 ^ m * sc.T ^ cG :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ w857782)
  have w540184 : 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH ≤ q' := by
    have h1 : sc.T ^ (cG + cH + 1) ≤ sc.T ^ cc := pow_le_pow_right₀ w857782 w074113
    have h2 : sc.T ^ (cG + cH + 1) = sc.T ^ cG * sc.T ^ cH * sc.T := by rw [pow_succ, pow_add]
    have h3 : 0 ≤ sc.T ^ cG * sc.T ^ cH := by positivity
    have h5 : sc.T ^ cG * sc.T ^ cH * 2 ≤ sc.T ^ cG * sc.T ^ cH * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    have w911673 : 2 * (sc.T ^ cG * sc.T ^ cH) ≤ sc.T ^ cc := by linarith
    calc 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH = 2 ^ m * (2 * (sc.T ^ cG * sc.T ^ cH)) := by ring
      _ ≤ 2 ^ m * sc.T ^ cc := mul_le_mul_of_nonneg_left w911673 (by positivity)
      _ ≤ q' := w751109
  obtain ⟨d, w579870, w877104, w660390, w143579⟩ := w870366 w168195 hX1 (one_le_pow₀ w857782) w540184
  have : NeZero d := ⟨w579870.ne'⟩
  have : NeZero (q * q') := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne q')⟩
  have w359501 : (d : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)) w143579
  have w942542 : (2 : ℝ) ^ m * sc.T ^ cG ≤ q' := w660390.trans w359501
  have w714531 : Real.log d ≤ sc.T / 4 :=
    (Real.log_le_log (by exact_mod_cast w579870) w359501).trans w466332
  have w521247 : ∀ j μ, min (a j μ) (1 / 2 : ℝ≥0) ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i :=
    fun j μ h => w054873 j μ (w803358 j μ h)
  have w143894 : Nonempty (w.w514595 sc q ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0)))) := by
    rw [w380171]
    exact w922695 _ q w660259 w395941 w502940 w402867 w670925
  have w119076 : ∃ ζ : w920300.w551197 w sc q' ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))),
      w920300.w648824.w464626 ζ := by
    rw [w380171]
    exact w115664 _ q' w361087 w502940 w395941 (fun j μ h => w054873 j μ (w890079 j μ h)) w942542 w466332
  exact hH (w := w) (sc := sc) (q := q') (q' := d) (Q := q) (a := a) (θ := 1 / 2) w889606 (by norm_num) w877104 w143579
    w724704 w142431 (w922695 a q w176902 hon w350689 w402867 w670925) (w922695 _ q w930557 w198999 w653995 w402867 w670925)
    (w922695 _ q w548232 w282096 w766418 w402867 w670925) (w115664 _ d w456819 w653995 w198999 w521247 w660390 w714531)
    (Q₂ := q * q') hQ₂ w797581 (w922695 a (q * q') w176902 hon w350689 w176548 w541146)
    (w922695 _ (q * q') w930557 w198999 w653995 w176548 w541146) w143894 w119076
    (w922695 _ q' w930557 w198999 w653995 le_rfl w887119) J J'

end w920300.v359527.w134787.w377994
