module
public import P.M26907
public import P.M39691
public import P.M46463
public import P.M33625
public import P.M11702
public import P.M42036
public import P.M02951

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w630382

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w537320 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (w908345 w402844 w066321 c : ℕ) (B : ℝ)
    (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p : R.supp,
      (R.L' p).w646443 * (R.L' p).g.η + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * (R.L' p).g.η) ≤
        8 * w231743.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have w000881 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp w000881
  refine ⟨x₀, ?_⟩
  intro w908345 w402844 w066321 c B w231743 R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ w231743.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ w231743.x := by linarith
  have hxpos : 0 < w231743.x := by linarith
  have w922451 : 2 ≤ Real.log w231743.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.w128842
  have w702812 : (1 : ℝ) ≤ cH := by exact_mod_cast R.w146648
  set w153377 : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with w084730
  set w094225 : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have w409957 : 0 ≤ |w094225| * Real.log w231743.x := mul_nonneg (abs_nonneg _) (by linarith)
  have w637417 : 0 ≤ |w153377| * Real.log w231743.x := mul_nonneg (abs_nonneg _) (by linarith)
  have w065921 : 3 * (|w153377| * Real.log w231743.x) + |w094225| * Real.log w231743.x + 3 ≤ w231743.x := by
    have e : (3 * |w153377| + |w094225|) * Real.log w231743.x = 3 * (|w153377| * Real.log w231743.x) + |w094225| * Real.log w231743.x := by ring
    linarith
  intro p
  have w276848 : (R.L' p).N₁ = ⌈w231743.x ^ (2 * (a + 30))⌉₊ := R.w968816 p.1 p.2
  have w094064 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * w231743.x ^ (a + 30)⌉₊ := R.w067251 p.1 p.2
  have w113729 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).w484530
  have w000213 : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).w646443 := (R.L' p).w749008
  have w354342 : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).w419725
  have w000845 : (R.L' p).w348346 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have w322517 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).w477225
  have w258957 : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).w132638
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set w374330 : ℝ := ((R.L' p).w646443 : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with w978582
  set t : ℝ := w231743.x ^ (a + 30) with ht
  have w011633 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have w117014 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := w113729 ▸ w011633
    exact pos_of_mul_pos_right h0 (by positivity)
  have w074495 : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, w094064]; exact Nat.le_ceil _
  have w239761 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left w074495 (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← w113729]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h w011633
  have w636564 : w231743.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : w231743.x ^ ((60 : ℕ) : ℝ) ≤ w231743.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, w276848]
    exact h1.trans (Nat.le_ceil _)
  have w491383 : w374330 * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * w374330 := by rw [w000213]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) w354342
    rw [Real.log_exp, hK] at h
    linarith
  have w247349 : 0 < R.Z := by linarith [R.w472339]
  have w985095 : Real.log R.Z ≤ |w094225| * Real.log w231743.x := by
    have h := Real.log_le_log w247349 R.w319990
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have w282177 : (0 : ℝ) < w231743.x ^ (27 : ℕ) := by positivity
  have w776793 : 0 < n1 := by linarith
  have w462571 : w231743.x * w231743.x ^ (27 : ℕ) ≤ w231743.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : w374330 * η * w231743.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : w374330 * η * n1 ≤ w231743.x := by linarith
    have h2 : w374330 * η * n1 * w231743.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 w282177.le]
    have h3 : w374330 * η * w231743.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 w776793
  have hu1 : 1 ≤ w231743.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have w513829 : (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * w231743.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ w231743.x ^ (a + 3))
    linarith
  have hut : w231743.x ^ (a + 3) * w231743.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).w348346 + 2 * η ≤ 2 * (n1 * η) := by
    rw [w000845]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left w117014.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * η) * w231743.x ^ (27 : ℕ) ≤ 4 := by
    have w308160 : 0 ≤ (R.L' p).w348346 + 2 * η := by
      rw [w000845]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) w117014.le
      linarith
    calc (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * η) * w231743.x ^ (27 : ℕ)
        ≤ (2 * w231743.x ^ (a + 3)) * (2 * (n1 * η)) * w231743.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (w231743.x ^ (a + 3) * w231743.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * w231743.x ^ (-27 : ℝ) = 8 / w231743.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ w282177]
  have e : (w374330 * η + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * η)) * w231743.x ^ (27 : ℕ) =
      w374330 * η * w231743.x ^ (27 : ℕ) + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).w348346 + 2 * η) * w231743.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


set_option maxHeartbeats 800000 in
theorem w658839 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p : R.supp, ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      haveI := w231743.w107780
      dist (R.w654339 X)
          (w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) ^ 2 ≤
        (w231743.I : ℝ) * w231743.x ^ (-25 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w625762, hB⟩ := w537320 (L := L) β₀ A a K₀ Q cH
  refine ⟨max cF 8, fun w402844 hc w908345 w066321 c B => ?_⟩
  have hcF : cF ≤ w402844 := le_trans (le_max_left _ _) hc
  have w139572 : 8 ≤ w402844 := le_trans (le_max_right _ _) hc
  obtain ⟨w943003, hxF⟩ := hF w402844 hcF w908345 w066321 c B
  refine ⟨max (max w943003 w625762) (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1)), fun w231743 R hx p X w698149 w073787 => ?_⟩
  have w163009 : w943003 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have w553116 : w625762 ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have w117650 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have w110546 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have w622675 : 100 ≤ w231743.x := by nlinarith
  have hx0 : 0 < w231743.x := by linarith
  have hx1 : 1 ≤ w231743.x := by linarith
  haveI := w231743.w107780
  obtain ⟨w332825, w480175, -, w577631, w884212, -, -, -, -, -, w585466, -⟩ := hxF w231743 R w163009
  have hX1 := hB w908345 w402844 w066321 c B w231743 R w553116 p
  set E : w541013 L := R.L' p with hE
  have w034648 : E.v364617 w402844 := R.w487660 p.1 p.2
  set f : R.w558414 → w541013.w263970 L := fun k => E.flat w231743.a₀ (R.S k) with w059655
  have w132343 : ∀ (b : Fin w231743.I) τ u, ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k : {k : R.w558414 // R.w600635 k = b},
      R.S k.1 (E.w196953 ^ i * τ) (u + i * Real.log E.P) ≤ (w231743.w246276 : ℝ) / 2 := by
    intro b τ u
    have := w480175 p b τ u
    simpa only [w317590.w173056 R.w600635 b] using this
  have w598843 : (0 : ℝ) ≤ w231743.w246276 / 2 := by positivity
  have w858944 : ∀ k τ j, f k τ j ≤ w231743.w246276 := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ w231743.w246276 / 2 :=
      w317590.w276304 (w332825 p (R.w600635 k)) w598843 (w132343 (R.w600635 k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ w231743.w246276 := by linarith [show (0 : ℝ) ≤ w231743.w246276 from Nat.cast_nonneg _]
    exact_mod_cast h2
  have ha := R.w128842
  have w081952 : (1 : ℝ) ≤ R.Z := by linarith [R.w472339]
  have w533376 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have w862283 : w231743.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ w533376
    have h3 : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.w357577]
  have w859824 : w231743.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ w862283
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hnx : (w231743.sc.n : ℝ) ≤ 2 * w231743.x := by
    have hn := w231743.w370779.n_eq
    have hce := Nat.ceil_lt_add_one hx0.le
    rw [hn]
    linarith
  have w019127 : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.w229224 := le_trans w139572 w034648.1
  have hU : w369767 (fun o (k : R.w558414) => X k o) :=
    w063112.w812984 (E := fun o (k : R.w558414) => X k o) (E' := fun o (b : Fin w231743.I) => w698149 b o) w073787
  have w399732 : ∀ k, w369767 (X k) := fun k => (w834876.mp hU).1 k
  have w236722 : ∀ k, w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 (E.v500975 (f k)) := fun k =>
    ⟨(w577631 k).1, (w577631 k).2.1, E.g, E.w654594, E.w989337, w541013.w481474.w680212 E (fun τ j => w858944 k τ j)⟩
  set w619415 : R.w558414 → w231743.w.W.M.F := fun k => R.ℛ.w293067 (w342988 w231743.a₀ (R.S k)) w231743.q (X k) with w003997
  set w281531 : R.w558414 → w231743.w.W.M.F := fun k => R.ℛ.w293067 (E.v500975 (f k)) w231743.q (X k) with hyc
  have w638293 : R.w654339 X = w381257 Finset.univ w619415 := rfl
  show dist (R.w654339 X) (w381257 Finset.univ w281531) ^ 2 ≤ (w231743.I : ℝ) * w231743.x ^ (-25 : ℝ)
  have w502324 : dist (R.w654339 X) (w381257 Finset.univ w281531) ^ 2 = ∑ k, dist (w619415 k) (w281531 k) ^ 2 := by
    rw [w638293]
    exact v476373.w527373 (w := w231743.w) hU w619415 w281531
      (fun k => R.ℛ.w252960 (X k) (w577631 k) w884212 (w399732 k)) (fun k => R.ℛ.w252960 (X k) (w236722 k) w884212 (w399732 k))
      (fun k => R.ℛ.fix (X k) (w577631 k) w884212 (w399732 k)) (fun k => R.ℛ.fix (X k) (w236722 k) w884212 (w399732 k))
  have hk : ∀ k, dist (w619415 k) (w281531 k) ^ 2 ≤
      w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.w999721 (by omega) (by omega) (w577631 k) (w236722 k) w884212 (w399732 k)
  have w465220 : ∀ b : Fin w231743.I, ∑ k : {k : R.w558414 // R.w600635 k = b},
      w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k.1)) (E.v500975 (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (w541013.w812916 (w332825 p b) w231743.w246276) ?_
    exact mul_le_mul_of_nonneg_left hX1 (by positivity)
  have w182475 : ∑ k, w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)) ≤
      w231743.I * (Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.w600635 (fun k => w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)))]
    calc _ ≤ ∑ _b : Fin w231743.I, (Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => w465220 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w857782 : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.w487912
  have w404670 : 0 < R.sc'.T := by linarith
  have w251178 : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.w229224)⁻¹ := E.w654594.1.1.1
    have w795835 : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.w229224 := pow_le_pow_right₀ w857782 hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ w081952 w139572) w034648.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos w404670 8) w795835)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 w404670.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ w404670 (le_self_pow₀ w857782 (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos w019127 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos w019127 2) (pow_le_pow_right₀ w081952 (by norm_num))
  have w893457 : (Fintype.card R.w558414 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.w558414 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul w585466 w251178 (mul_nonneg R.sc'.w126749.le (sq_nonneg _)) w019127.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ w019127.ne', one_mul]
  have hs1 : ∑ k, dist (w619415 k) (w281531 k) ^ 2 ≤ ∑ k, w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)) +
      Fintype.card R.w558414 * (R.sc'.e * R.sc'.T ^ 2) := by
    calc _ ≤ ∑ k, (w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w353514 : w231743.x ^ (-27 : ℝ) = (w231743.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have w429335 : w231743.x ^ (-25 : ℝ) = (w231743.x ^ 25)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  set u : ℝ := (w231743.x ^ 25)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hx2 : (0 : ℝ) < w231743.x ^ 2 := by positivity
  have w952708 : (w231743.x ^ 27)⁻¹ = u * (w231743.x ^ 2)⁻¹ := by
    rw [hu, show w231743.x ^ 27 = w231743.x ^ 25 * w231743.x ^ 2 by ring, mul_inv]
  have hdx : 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ w231743.x := by linarith
  have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * w231743.sc.n * 8 ≤ (16 / 100) * w231743.x ^ 2 := by
    have w579870 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnx w579870
    have h2 := mul_le_mul_of_nonneg_right hdx hx0.le
    nlinarith
  have hB1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ)) ≤ (16 / 100) * u := by
    rw [w353514, w952708]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * w231743.sc.n * (8 * (u * (w231743.x ^ 2)⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * w231743.sc.n * 8) * (w231743.x ^ 2)⁻¹ * u := by ring
      _ ≤ ((16 / 100) * w231743.x ^ 2) * (w231743.x ^ 2)⁻¹ * u := by gcongr
      _ = (16 / 100) * u := by field_simp
  have w336062 : R.Z⁻¹ ≤ u / 100 := by
    have h1 : 100 * w231743.x ^ 25 ≤ R.Z := by
      have h2 : 100 * w231743.x ^ 25 ≤ w231743.x * w231743.x ^ 25 := mul_le_mul_of_nonneg_right w622675 (by positivity)
      have h3 : w231743.x * w231743.x ^ 25 ≤ w231743.x ^ (120 : ℕ) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
      linarith
    calc R.Z⁻¹ ≤ (100 * w231743.x ^ 25)⁻¹ := inv_anti₀ (by positivity) h1
      _ = u / 100 := by rw [hu, mul_inv]; ring
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have hI0 : (0 : ℝ) ≤ w231743.I := by linarith
  have w137697 : (w231743.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ))) ≤
      w231743.I * ((16 / 100) * u) := mul_le_mul_of_nonneg_left hB1 hI0
  rw [w502324, w429335]
  have w593586 : u / 100 ≤ w231743.I * u / 100 := by
    have := mul_le_mul_of_nonneg_right hI1 hu0.le
    linarith
  nlinarith [hs1, w182475, w893457, w137697, w336062, w593586]

end w920300.w630382

end
