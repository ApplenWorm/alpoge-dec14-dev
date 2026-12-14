import P.M50478

namespace w595962.v240081

open w242173.K w123946 Matrix w807688 NumberField Height Module CategoryTheory AlgebraicGeometry w544855 Filter MonObj
open w630365 (w186652 w864268)
open w630365.w864268

namespace w194368

variable {K : w186652} [NumberField K] {A : w864268 K} {m : ℕ}

private def w961102 (c : A.w874488 m) : w874488 A.w521366.w944370.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def w231031 (P : A.v801307) : w300491 A.w521366.w944370 (RingHom.id K) := Additive.ofMul P

private theorem w774655 (A : w864268 K) : ∃ (ε : w340002 →+* ℂ) (U : _) (t : Fin (dim A.w521366.w944370) → _)
    (u : _ →+ w300491 _ (ε.comp (algebraMap K w340002))), w236420 (X := A.w521366.w944370) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (w340002 →+* ℂ) := ⟨(IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((w630365.w395860.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K w340002))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem w324182 {x c d : ℝ} (hd : 1 ≤ d) (h : x * d ≤ c) : x ≤ |c| := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (abs_nonneg c)
  · nlinarith [le_abs_self c]

private theorem w909694 (un : w436331) (rules : w379968) {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}
    {Y : w544855 g k Γ} {a : V (Fin g)} (fixed : Y.w847327 a) (j : ℕ) : Y.w847327 (j • a) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_smul]
    intro σ
    have := (un _ _ _ Y σ).2.1 0 0 (by simp)
    have e : v382633 (0 : w811617 (Fin g)) = 0 := by ext <;> simp [v382633]
    rwa [e] at this
  · exact ((rules _ _ _ Y a 0 fixed).2 j (j • a) hj.ne' (by simp)).1

theorem w294006 (un : w436331) (field : w956239) (free : w221754) (compare : v687229)
    (rules : w379968) (lift : w860681) (law : w895648) (w898501 : w166705) (point : w044291)
    (limit : w011453) (X : A.w874488 m) (P : A.v801307) : ∃ q, X.w938576 P q := by
  obtain ⟨ε, U, t, u, hu⟩ := w774655 A
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (w961102 X) U t u hu
  obtain ⟨Y, hY⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨w129731, ne, -⟩ := w898501 K _ ε m _ U t u hu k Z Y hY
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z Y (w231031 P) hY
  have index := w560821 (K := K) (e := ε)
  have w431396 := w909694 un rules fixed
  have key (j : ℕ) : ∃ w : (Fin 4 → Fin m) → K, v760179 (ε.comp (algebraMap K w340002)) w (Z.v586606 · (j • a)) ∧
      X.v319926 (P ^ j) + X.v319926 (P ^ j)⁻¹ = logHeight w / (2 * finrank ℚ K) := by
    obtain ⟨x, hx⟩ := w220391 X (P ^ j)
    obtain ⟨x', hx'⟩ := w220391 X (P ^ j)⁻¹
    obtain ⟨w, hw, e⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    refine ⟨w, hw, ?_⟩
    rw [w726306 X hx, w726306 X hx', e]
    field_simp
  choose w hw w291673 using key
  obtain ⟨w797567, w730204, w384715⟩ := field _ _ _ Y 4 (by norm_num) ⟨2, rfl⟩
  obtain ⟨L, _, _, i, -, hL⟩ := w384715 _ index.1 le_rfl
  choose y hy using fun j : ℕ => hL (j • a) (w431396 j)
  obtain ⟨ℓ, hℓ⟩ := limit _ 4 Y.Ω (((4 : ℕ) : ℝ) • a) L i y Y.w499241 (by norm_num) dvd_rfl fun j => by
    convert hy j using 1
    funext b
    simp only [w871485]
    rw [smul_comm]
  obtain ⟨L₁, _, _, i₁, c₁, h₁⟩ := compare _ _ _ Y 2 4 _ _ Z.v586606 (w871485 4 Y.Ω) index.1 w129731 w797567 ne
  obtain ⟨L₂, _, _, i₂, c₂, h₂⟩ := compare _ _ _ Y 4 2 _ _ (w871485 4 Y.Ω) Z.v586606 index.1 w797567 w129731 w730204
  have d₁ : (1 : ℝ) ≤ finrank ℚ L₁ := Nat.one_le_cast.2 finrank_pos
  have d₂ : (1 : ℝ) ≤ finrank ℚ L₂ := Nat.one_le_cast.2 finrank_pos
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j,
      D j = 16 * (logHeight (w j) / finrank ℚ K) - 4 * (logHeight (y j) / finrank ℚ L) := ⟨_, fun _ => rfl⟩
  have bound (j : ℕ) : |D j| ≤ |c₁| + |c₂| := by
    obtain ⟨x₁, y₁, hx₁, hy₁, le₁⟩ := h₁ _ (w431396 j)
    obtain ⟨x₂, y₂, hx₂, hy₂, le₂⟩ := h₂ _ (w431396 j)
    have e₁ := (div_eq_iff (by positivity)).1 (free _ L₁ K i₁ _ _ x₁ (w j) hx₁ (hw j))
    have e₂ := (div_eq_iff (by positivity)).1 (free _ L₁ L i₁ i _ y₁ (y j) hy₁ (hy j))
    have e₃ := (div_eq_iff (by positivity)).1 (free _ L₂ L i₂ i _ x₂ (y j) hx₂ (hy j))
    have e₄ := (div_eq_iff (by positivity)).1 (free _ L₂ K i₂ _ _ y₂ (w j) hy₂ (hw j))
    rw [e₁, e₂] at le₁
    rw [e₃, e₄] at le₂
    push_cast at le₁ le₂
    have a₁ := w324182 d₁ (x := - D j) (c := c₁) (by rw [hD]; linarith)
    have a₂ := w324182 d₂ (x := D j) (c := c₂) (by rw [hD]; linarith)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg c₁, abs_nonneg c₂]
  have t₁ : Tendsto (fun j : ℕ => logHeight (y j) / (j : ℝ) ^ 2 / (16 * finrank ℚ L)) atTop
      (nhds (ℓ / (16 * finrank ℚ L))) :=
    hℓ.div_const _
  have t₂ : Tendsto (fun j : ℕ => D j / (64 * (j : ℝ) ^ 2)) atTop (nhds 0) := by
    have sq : Tendsto (fun j : ℕ => 64 * (j : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun j => ?_) ((tendsto_const_nhds (x := |c₁| + |c₂|)).div_atTop sq)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (j : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (bound j) (by positivity)
  refine ⟨_, (t₁.add t₂).congr fun j => ?_⟩
  rw [w291673 j, hD]
  ring

end w194368

theorem w395860 : w436331 → w956239 → w221754 → v687229 → w379968 → w860681 → w895648 → w166705 →
    w044291 → w011453 → w630365.w194368 :=
  fun un field free compare rules lift law w898501 point limit =>
    ⟨fun _ _ A => ⟨w194368.w465219 A, fun P => ⟨w194368.w506643 P, fun _ X =>
      ⟨w194368.w220391 X P, fun _ hy => w194368.w726306 X hy,
        w194368.w294006 un field free compare rules lift law w898501 point limit X P⟩⟩⟩,
      w194368.w353915⟩

end w595962.v240081
