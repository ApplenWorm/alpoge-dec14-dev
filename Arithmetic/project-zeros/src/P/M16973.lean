module

public import P.M26907
public import P.M39691
public import P.M60244
public import P.M64965
public import P.M41504
public import P.M11702
public import P.M88122
public import P.M27767

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w560429

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w464478 {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} (S : w379801 h c p) (y y' : h.W.M.F) {n : S.X}
    (hn : S.w907786 n = 0) : |S.b y n - S.b y' n| ≤ dist y y' * dist n v887503.o := by
  have w749115 : w357961.v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  have key := (S.v485645.w453492 y y').2.2.2.2 n v887503.o hn S.v485645.w464316
  rw [S.v485645.w206923, S.v485645.w206923, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (w357961.w560912.w473092 w749115 y y') dist_nonneg)

theorem w396215 {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L} (S : w379801 h c p) (y : h.W.M.F) :
    dist (S.v885041 y) v887503.o ≤ w225675 y := by
  have w749115 : w357961.v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  exact le_trans (le_of_eq (S.v485645.w128974 y)) (w357961.w560912.w257955 w749115 y)

theorem w457333 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ (120 : ℕ) ≤ x ^ (4 * (a + 30)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

theorem w365104 {x : ℝ} (hx : 16 ≤ x) :
    ⌈x⌉₊ ≤ ⌈x * Real.log x ^ 2⌉₊ ∧ ((⌈x * Real.log x ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have w239942 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
    rwa [Real.log_exp] at h
  have w246520 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hsq : 1 ≤ Real.log x ^ 2 := by nlinarith
  have w227713 : Real.log x ^ 2 ≤ x ^ 2 := by nlinarith
  refine ⟨Nat.ceil_mono (by nlinarith), ?_⟩
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ x * Real.log x ^ 2)
  have hx3 : x * Real.log x ^ 2 ≤ x ^ 3 := by nlinarith
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  linarith

theorem w488022 {x I d r s : ℝ} (hx : 16 ≤ x) (hI : 0 ≤ I) (hr0 : 0 ≤ r) (hs : 0 ≤ s)
    (w469865 : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hr : r ≤ s * Real.sqrt I * x ^ 2) :
    d * r ≤ I * s * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hu : x ^ (-25 : ℝ) = (x ^ (-(25 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h0 : 0 ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by positivity
  have w484462 : d ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI, ← hu]; exact w469865
    nlinarith
  have w036682 : x ^ (-(25 : ℝ) / 2) * x ^ 2 ≤ x ^ (-8 : ℝ) / 8 := by
    have h2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have w112245 : 16 ≤ x ^ ((5 : ℝ) / 2) := by
      calc (16 : ℝ) ≤ x := hx
        _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have w833991 : x ^ (-(25 : ℝ) / 2) * x ^ (2 : ℝ) = x ^ (-8 : ℝ) * (x ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; norm_num
    have hinv : (x ^ ((5 : ℝ) / 2))⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) w112245).trans (by norm_num)
    have w376869 : 0 ≤ x ^ (-8 : ℝ) := by positivity
    rw [h2, w833991]
    nlinarith
  have w939158 : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI
  calc d * r ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) * (s * Real.sqrt I * x ^ 2) :=
        mul_le_mul w484462 hr hr0 h0
    _ = (Real.sqrt I * Real.sqrt I) * s * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by ring
    _ = (I * s) * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by rw [w939158]
    _ ≤ (I * s) * (x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left w036682 (by positivity)
    _ = I * s * x ^ (-8 : ℝ) / 8 := by ring

theorem w641565 {x Z q₀ P I w246276 h β : ℝ} (hx : 16 ≤ x) (w512847 : x ^ (120 : ℕ) ≤ Z) (hq₀ : 1 ≤ q₀)
    (hP : P ≤ q₀ ^ 2) (hP0 : 0 < P) (hI : 1 ≤ I) (w125084 : 1 ≤ w246276) (hh : 0 < h) (hβ : β = h * x / q₀ ^ 3) :
    β * Z * (Z ^ 2)⁻¹ ≤ I * (w246276 * (h * x) / P) * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have w418287 : 0 < x ^ 8 := by positivity
  have w596267 : 8 * x ^ 8 ≤ Z := by
    have hsplit : x ^ (120 : ℕ) = x ^ 8 * x ^ 112 := by rw [← pow_add]
    have w774608 : 8 ≤ x ^ 112 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    nlinarith
  have w019127 : 0 < Z := by linarith
  have w190203 : 0 < q₀ := by linarith
  have hneg : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hq3 : q₀ ^ 2 ≤ q₀ ^ 3 := pow_le_pow_right₀ hq₀ (by norm_num)
  have hlhs : β * Z * (Z ^ 2)⁻¹ = h * x / (q₀ ^ 3 * Z) := by rw [hβ]; field_simp
  rw [hlhs, hneg]
  have hc : P * (8 * x ^ 8) ≤ q₀ ^ 3 * Z := mul_le_mul (hP.trans hq3) w596267 (by positivity) (by positivity)
  calc h * x / (q₀ ^ 3 * Z) ≤ h * x / (P * (8 * x ^ 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    _ ≤ (I * w246276) * (h * x / (P * (8 * x ^ 8))) := le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ = I * (w246276 * (h * x) / P) * (x ^ 8)⁻¹ / 8 := by field_simp

theorem w856125 {x Z T q₀ P I w246276 h a : ℝ} (hx : 16 ≤ x) (ha : 0 ≤ a)
    (w512847 : q₀ ^ 3 * x ^ (4 * (a + 30)) ≤ Z) (hT : Z ≤ T) (hq₀ : 1 ≤ q₀) (hP : 1 ≤ P) (hI1 : 1 ≤ I)
    (hI : I ≤ x ^ a) (w598843 : 0 ≤ w246276) (w125084 : w246276 ≤ 2 * x ^ 3) (hh : 0 < h) :
    w246276 * (h * x) / P * Real.sqrt I * x ^ 2 ≤ h * x / q₀ ^ 3 * Z * T := by
  have hx0 : 0 < x := by linarith
  have w190203 : 0 < q₀ := by linarith
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have hhx : 0 < h * x := by positivity
  have w939158 : Real.sqrt I ≤ I := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ I), Real.sqrt_nonneg I]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have w619423 : x ^ (4 * (a + 30)) = x ^ a * x ^ (3 * a + 120) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h120 : x ^ (120 : ℕ) ≤ x ^ (3 * a + 120) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h5 : 2 * x ^ 5 ≤ x ^ (120 : ℕ) := by
    have hsplit : x ^ (120 : ℕ) = x ^ 5 * x ^ 115 := by rw [← pow_add]
    have w163191 : 2 ≤ x ^ 115 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    have : 0 < x ^ 5 := by positivity
    nlinarith
  have w081952 : x ^ (4 * (a + 30)) ≤ Z / q₀ ^ 3 := by rw [le_div_iff₀ hq3]; linarith
  have w857782 : 1 ≤ T := by
    have : 1 ≤ q₀ ^ 3 * x ^ (4 * (a + 30)) := by
      have h1 : 1 ≤ q₀ ^ 3 := one_le_pow₀ hq₀
      have h2 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
    linarith
  have hs0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  have w388569 : 0 ≤ Z := (mul_nonneg hq3.le (Real.rpow_nonneg hx0.le _)).trans w512847
  calc w246276 * (h * x) / P * Real.sqrt I * x ^ 2 ≤ w246276 * (h * x) * I * x ^ 2 := by
        have : w246276 * (h * x) / P ≤ w246276 * (h * x) := div_le_self (by positivity) hP
        gcongr
    _ ≤ 2 * x ^ 3 * (h * x) * x ^ a * x ^ 2 := by gcongr
    _ = (h * x) * (x ^ a * (2 * x ^ 5)) := by ring
    _ ≤ (h * x) * (x ^ a * x ^ (3 * a + 120)) := by gcongr; linarith
    _ = (h * x) * x ^ (4 * (a + 30)) := by rw [w619423]
    _ ≤ (h * x) * (Z / q₀ ^ 3) := by gcongr
    _ ≤ (h * x) * (Z / q₀ ^ 3) * T :=
        le_mul_of_one_le_right (mul_nonneg hhx.le (div_nonneg w388569 hq3.le)) w857782
    _ = h * x / q₀ ^ 3 * Z * T := by ring

theorem w069544 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p ∈ R.w361913, ∀ v : Fin w231743.I → w541013.w556548 L, (∀ b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v b)) →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      haveI := w231743.w107780
      ∑ k, (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
          ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 v X w698149)) - w231743.I * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) / 4 ≤
        (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 v X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := w920300.w192360.w166078 (L := L) 1 2
  obtain ⟨cF, hF⟩ := w920300.w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w930378, hD⟩ := w920300.w630382.w658839 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w593578, hP⟩ := w920300.w468437.w437938 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cS cF) (max (max w930378 w593578) 1), fun w402844 w380836 w908345 w066321 c B => ?_⟩
  have w799368 : cS ≤ w402844 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w380836
  have w905552 : cF ≤ w402844 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w380836
  have w886360 : w930378 ≤ w402844 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) w380836
  have w445687 : w593578 ≤ w402844 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) w380836
  have w064533 : 1 ≤ w402844 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) w380836
  obtain ⟨w943003, hxF⟩ := hF w402844 w905552 w908345 w066321 c B
  obtain ⟨w600782, hxD⟩ := hD w402844 w886360 w908345 w066321 c B
  obtain ⟨w130748, hxP⟩ := hP w402844 w445687 w908345 w066321 c B
  refine ⟨max (max w943003 w600782) (max w130748 16), ?_⟩
  intro w231743 R hx p hp v w573381 X w698149 w073787
  have := w231743.w107780
  have w163009 : w943003 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have w648890 : w600782 ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have w808739 : w130748 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have w874153 : 16 ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < w231743.x := by linarith
  obtain ⟨w947021, -, -, -, w223311, -, -, -, -, -, hcard, -⟩ := hxF w231743 R w163009
  have hp' := hp
  simp only [w497097.w361913, Finset.mem_filter, Finset.mem_attach, true_and] at hp'
  have w158248 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact_mod_cast h.2
    · exfalso; have := R.w423972; omega
  have h5 : 5 ≤ (p.1.1.P : ℕ) := (R.L' p).w982104
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have w533376 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have w019127 : (0 : ℝ) < R.Z := by linarith [R.w472339]
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos w019127 _) R.w723118
  have w281617 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have w921384 : (R.q₀ : ℝ) ^ 3 * w231743.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      pow_le_pow_right₀ w533376 (by omega)
    have h2 : 0 ≤ w231743.x ^ (4 * (a + 30)) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans R.w357577
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ w533376
  have w931850 : w231743.x ^ (120 : ℕ) ≤ R.Z := by
    have h1 := w457333 (by linarith : (1 : ℝ) ≤ w231743.x) R.w128842
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hq3).trans w921384)
  obtain ⟨w256826, w663627⟩ := w365104 w874153
  have w492799 : ⌈w231743.x⌉₊ ≤ w231743.w246276 := w256826
  have w822319 : (w231743.w246276 : ℝ) ≤ 2 * w231743.x ^ 3 := w663627
  have w254087 : 1 ≤ w231743.w246276 := lt_of_lt_of_le (Nat.ceil_pos.2 hx0) w492799
  have h3 : 2 * w231743.x ^ 3 ≤ w231743.x ^ (120 : ℕ) := by
    have hsplit : w231743.x ^ (120 : ℕ) = w231743.x ^ 3 * w231743.x ^ 117 := by rw [← pow_add]
    have w772767 : 2 ≤ w231743.x ^ 117 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ w231743.x) (by norm_num))
    have : 0 < w231743.x ^ 3 := by positivity
    nlinarith
  have w176121 : (w231743.w246276 : ℝ) ≤ R.Z := (w822319.trans h3).trans w931850
  have w363919 : ∀ k, (R.L' p).w323743 w231743.w246276 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q := by
    intro k
    unfold w541013.w323743
    refine ⟨w254087, ?_, w176121, ?_, w223311⟩
    · have : (w231743.w246276 : ℝ) ≤ (R.sc'.n : ℝ) := w176121.trans R.w941426
      exact_mod_cast this
    · refine w920300.w541013.w481474.w680212 _ (fun τ j => ?_)
      have h := w920300.w541013.w231238 (w947021 p (R.w600635 k)) ⟨k, rfl⟩ τ j
      have hn : w231743.sc.n ≤ w231743.w246276 := by rw [w231743.w370779.n_eq]; exact w492799
      exact h.trans hn
  have w633277 := w073787
  unfold w497097.w903134 at w633277
  have w691673 : (R.L' p).w295295 (q := fun _ => w231743.q) X := by
    unfold w541013.w295295
    first
      | exact w357961.w080701.w063112.w812984 w633277
      | exact w357961.w080701.w812984 w633277
      | exact w357961.w080701.w369767.v206528 w633277
  have w034648 : (R.L' p).v364617 cS := w541013.v364617.mono w799368 (R.w487660 p.1 p.2)
  have w753256 : (Fintype.card R.w558414 : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have hvol : (R.w120706 p.1).w907786 ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 v X w698149)) = 0 :=
    ((R.w120706 p.1).v485645.w453492 (R.w131330 p.1 p.2 v X w698149) 0).2.1
  have hr : dist ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 v X w698149)) v887503.o ≤
      w231743.w226739 p.1 * Real.sqrt w231743.I * w231743.x ^ 2 :=
    (w396215 _ _).trans (hxP w231743 R w808739 p hp v w573381 X w698149 w073787)
  have w869705 : 0 < R.β := by
    rw [R.β_eq]; exact div_pos (mul_pos hh hx0) (pow_pos (by linarith) 3)
  have w459112 : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold w541013.A
    have hg : (R.L' p).g.β = R.β := R.w174129 p.1 p.2
    rw [hg]
    exact Real.coe_toNNReal _ (mul_pos w869705 w019127).le
  have w658307 : R.Z ≤ R.sc'.T := by
    have w763428 : w402844 ≤ (R.L' p).w229224 ∧ R.Z ^ w402844 ≤ R.sc'.T ∧ _ := R.w487660 p.1 p.2
    exact (le_self_pow₀ (by linarith [R.w472339]) (by omega)).trans w763428.2.1
  have w497236 : w231743.w226739 p.1 = w231743.w246276 * (w231743.h * w231743.x) / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hT : dist ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 v X w698149)) v887503.o ≤
      ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [w459112]
    refine hr.trans ?_
    rw [w497236, R.β_eq]
    exact w856125 w874153 R.w128842 w921384 w658307 w533376 hP1 hI1 w231743.w420302 (Nat.cast_nonneg _) w822319 hh
  have h1 : ∑ k, (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
        ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 v X w698149)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
      (R.w120706 p.1).b (w381257 Finset.univ fun k =>
          R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
        ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 v X w698149)) :=
    hS (R.L' p) w034648 w231743.w246276 (fun k => (R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) (fun _ => w231743.q) X
      w753256 w363919 w691673 _ hvol hT
  have h2 := w464478 (R.w120706 p.1) (R.w654339 X) (w381257 Finset.univ fun k =>
      R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) hvol
  have h2' := (abs_le.1 h2).1
  have w469865 := hxD w231743 R w648890 p X w698149 w073787
  have w252251 : 0 ≤ w231743.w226739 p.1 := by
    rw [w497236]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_pos hh hx0).le) (Nat.cast_nonneg _)
  have w728137 := w488022 w874153 (by linarith) dist_nonneg w252251 w469865 hr
  have hbase : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ w231743.I * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) / 8 := by
    rw [w459112]
    exact w641565 w874153 w931850 w533376 w158248 (by linarith) hI1 (by exact_mod_cast w254087) hh R.β_eq
  linarith

end w920300.w560429

end
