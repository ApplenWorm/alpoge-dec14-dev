import P.M13326
import P.M89735

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

private theorem w981632 (hM : M ≠ 0) (f : w340506 (Fin g) → w340506 (Fin g))
    (h₁ : ∀ b : v892385 (Fin g) M, v154270 M (f (w680086 b)) 0)
    (h₂ : ∀ b : v892385 (Fin g) M, ∃ b' : v892385 (Fin g) M,
      v154270 1 (f (w680086 b')) (w680086 b)) :
    ∃ (σ : v892385 (Fin g) M → v892385 (Fin g) M) (η : v892385 (Fin g) M → ℂ),
      Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧
        (∀ b, v154270 1 (f (w680086 b)) (w680086 (σ b))) ∧ ∀ e Ω z b,
        w855666 b • w393588 e Ω z (f (w680086 b)) = η b • w855666
          (σ b) • w393588 e Ω z (w680086 (σ b)) := by
  have h₃ (b : v892385 (Fin g) M) :
    ∃ (b' : v892385 (Fin g) M) (l : _),
    f (w680086 b) = w680086 b' + w099752 l := by
    obtain ⟨b', l, e⟩ := (h₁ b).w033163 hM
    exact ⟨b', l, by simpa [v422919, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : v154270 1 (f (w680086 b)) (w680086 (σ b)) :=
    ⟨l b, by simp [hσ, v422919]⟩
  refine ⟨σ, fun b =>
    w855666 b * w244397 (((l b).1 ⬝ᵥ (l b).2 : ℤ) + w040172 (w680086 (σ b))
      (w099752 (l b))) / w855666 (σ b),
    fun b => (h₂ b).imp fun b' e => w276772 ((h₄ b').symm.trans e),
      fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : v892385 (Fin g) M) : w855666 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, w864774, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, w910223 hM]
    simp
  · rw [hσ, w610833, smul_smul, smul_smul,
      div_mul_cancel₀ _ (show w855666 (σ b) ≠ 0 from w232323 _)]

theorem v818345.w660104 (T : v818345 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : w432204 g M, ∀ Ω W κ a, w021954 Ω → w021954 W → T.w643928 Ω W κ →
      s.w891620 (Ω, w635763 Ω a) (W, w635763 W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.w849549
  obtain ⟨σ, η, hσ, hη, hc, w908846⟩ := w981632 hM γ.map (fun b => ((γ.w819990 M _ _).2
    (w032708 hM dvd_rfl b)).trans (γ.map_zero.w955924 h₂ hM))
    fun b => γ.w762899 hM h₂ (w032708 hM dvd_rfl b)
  have k (b : v892385 (Fin g) M) : (γ.phase (w680086 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by
      ring, pow_mul, w881204, ← v422919, γ.w033751 M _ h₂,
        one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (w680086 b) * η b) fun b =>
    γ.phase (w680086 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a w976298 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ :=
      hχ q ((γ.w819990 4 _ _).1 (hq.trans (γ.map_zero.w955924 (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.v873494 two_ne_zero (one_dvd 2)).trans ((γ.w819990 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := w402069 w976298 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.w417150 w976298 hW
  obtain ⟨d₃, B₃, w663637, t₃, e₃⟩ := w402069 hW (w635763 W (T.map a)) (-T.map a)
  have z₃ : w635763 W (T.map a) + w635763 W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), w731808]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) w663637, B₃ * B₂ * B₁, by
    simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (w680086 b) * η b) • w899672 M _ (.inl (σ b))) ᵥ* _
    rw [w071254 w976298, w071254 hW, mul_smul, ← w908846, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (w680086 b) * η b) • w899672 M _ (.inr (σ b)))
      ᵥ* _
    rw [w177509 w976298, w177509 hW, mul_smul (γ.phase _), ← w908846, (e₁ _).2, e₂, (e₃ _).2, hφ,
      hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : w244397 (w040172 (w680086 b) a) * w244397
      (w040172 (v422919 2 T.w755921) (T.map a + T.map (w680086 b))) *
        w244397 (w040172 (T.map a + (T.map (w680086 b) + v422919 2 T.w755921))
          (-T.map a)) =
        w244397 (w040172 (v422919 2 T.w755921) (T.map (w680086 b))) := by
      rw [← w928827, ← w928827, ← ofReal_add, ← ofReal_add,
        ← T.sym_map (w680086 b)]
      congr 2
      simp only [w040172, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination w855666 b * d₁ * κ * d₃ * e

theorem w428862 (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ s : w432204 g M,
    ∀ Ω z, w021954 Ω → s.w891620 (Ω, z + w635763 Ω (v422919 M l)) (Ω, z) := by
  have h₀ : v154270 M (v422919 M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, w908846⟩ :=
    w981632 hM (v422919 M l + ·) (fun b => (w726796 _ b).trans h₀)
    fun b => (((w032708 hM dvd_rfl b).trans
      h₀.symm).w033163 hM).imp fun _ => v154270.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b =>
    w244397 (w040172 (w680086 b) (v422919 M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z w976298 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, w881204, v422919,
      w478646, w844390, w699023]
    generalize (w881019 b).1 ⬝ᵥ l.2 - (w881019 b).2 ⬝ᵥ l.1 = k
    rw [w244397, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := w402069 w976298 z (v422919 M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • w899672 M _ (.inl b)) ᵥ* _
    rw [w071254 w976298, w071254 w976298, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((w244397 (w040172 (w680086 b) (v422919 M l)) * η b) • w899672
      M _ (.inr (σ b))) ᵥ* _
    rw [w177509 w976298, w177509 w976298, mul_smul, ← w908846, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g}

theorem w432204.w280352 :
    ∃ s : w432204 g M, s.v223920 ∧ s.w581994 = w899672 M := by
  let s : w432204 g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _,
      fun _ h => h⟩
  have h : s.w581994 = w899672 M := by
    funext P r
    simp [w432204.w581994, s]
  have k (P) : s.w891620 P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, w971137.v122109, fun r => by
    simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem w432204.w904714 (r s : w432204 g M) :
    ∃ u : w432204 g M, ∀ P Q R, r.w891620 P Q → s.w891620 Q R → u.w891620 P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.w088344.comp r.w088344, s.w152155.comp r.w152155,
    fun x => by rw [mul_pow, r.w033751, s.w033751,
      one_mul], fun χ h => s.w537560 _ (r.w537560 χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', w090228, w761428, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero w090228 c0, mul_ne_zero w761428 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, w432204.w581994, h', w432204.w581994, w432204.w581994, Sum.map_map,
    Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem w432204.v223920.w904714 {r s : w432204 g M} (hr : r.v223920)
    (hs : s.v223920) :
    ∃ u : w432204 g M, u.v223920 ∧ ∀ P Q R, r.w891620 P Q → s.w891620 Q R →
      u.w891620 P R := by
  obtain ⟨u, hu⟩ := r.w904714 s
  refine ⟨u, ⟨fun X hX => ?_, fun Z w512847 => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, w512847, e'⟩ := hs.1 Y hY
    exact ⟨Z, w512847, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z w512847
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem w510370 {K : ℕ} (h : w652623 K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, w090440 P (fun i => n i / M) ≤ w090440 P fun i =>
      l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | w090440 P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * w090440 P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i,
      b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ =>
        sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [w090440, mul_add] at h2
    have w911673 : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at w911673
      exact w911673.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : w090440 P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by
    simp [w090440, w463381]
  obtain ⟨n, hn, min⟩ :=
    Set.exists_min_image _ (fun n : Fin g → ℤ => w090440 P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : w090440 P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem w216764 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : w340506 (Fin g))
    (x : Fin g → ℝ) :
    w090440 (Ω, z + w635763 Ω a) x = w090440 (Ω, z) (x + a.1) - w090440 (Ω,
      z) a.1 := by
  have e (i) : (w635763 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← w436713]; simp [w635763, w903786]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [w090440, w463381, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib,
    mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem v354052.w811406 (h : v354052 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, w757441 M (Ω, w) ∧ z = w + w635763 Ω (v422919 M l) := by
  obtain ⟨n, hn⟩ := w510370 (P := (Ω, z)) h.v834982 hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ w903786 x) i).re
  refine ⟨(-n, fun i => M * m i), z + w635763 Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l =>
    ?_⟩, ?_⟩
  · have : ((z + w635763 Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ w903786 x) i).re - m
      i := by
      simp [w635763, w903786]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [w216764 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : v422919 M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [v422919, w099752, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.w499241.w643088
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem w660104 (hM : M ≠ 0) (h₂ : Even M) (h : w021954 Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen v155653 Ω W) (z : Fin g → ℂ) :
    ∃ (s : w432204 g M) (w : Fin g → ℂ), s.v223920 ∧ s.w891620 (Ω, z) (W, w) := by
  have w020667 {Z : Matrix (Fin g) (Fin g) ℂ} (k : w021954 Z) (w) :
    ∃ a, w635763 Z a = w := by
    obtain ⟨E, hE⟩ := k.w643088
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := w432204.w280352 (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, w971137.v122109, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.w862070
    obtain ⟨s, hs⟩ := T.w660104 hM h₂
    have k (Z) (w512847 : w021954 Z) (a) :
      s.w891620 (Z, w635763 Z a) (f Z, w635763 (f Z) (T.map a)) :=
      (hf Z w512847).2.2.elim fun κ => hs _ _ κ a w512847 (hf Z w512847).1
    have mod : s.v223920 := by
      constructor
      · rintro ⟨Z, v⟩ w512847
        obtain ⟨a, rfl⟩ := w020667 (Z := Z) w512847 v
        exact ⟨_, (hf Z w512847).1, k Z w512847 a⟩
      · rintro ⟨Z, v⟩ w512847
        obtain ⟨a, rfl⟩ := w020667 (Z := Z) w512847 v
        obtain ⟨Y, hY, rfl⟩ := (hf Z w512847).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.w904714 mod
    obtain ⟨a, rfl⟩ := w020667 (w923339 c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (w923339 c h) a)⟩

theorem w811406 (hM : M ≠ 0) (h₂ : Even M) (h : w021954 P.1) :
    ∃ (s : w432204 g M) (Q : w312489 g), s.v223920 ∧ w757441 M Q ∧
      s.w891620 P Q := by
  obtain ⟨W, hW, c⟩ := w453894 h
  obtain ⟨r, v, r₁, r₂⟩ := w660104 hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.w811406 hM v
  obtain ⟨s, hs⟩ := w428862 (g := g) hM l
  have mod : s.v223920 := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - w635763 X.1 (v422919 M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + w635763 X.1 (v422919 M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - w635763 X.1 (v422919 M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.w904714 mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.w499241)⟩

end w595962

end
