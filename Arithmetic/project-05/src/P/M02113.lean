import P.M68268
import P.M07315
import P.M51710

open w403962.v724242 w403962.w732699
namespace w595962.w325710

variable {g N M s k : ℕ}

theorem w035732 {q : ℕ} {x y : (Fin g → ℤ) × (Fin g → ℤ)} : v341837 q x y ↔ ∃ t, x = y + q • t := by
  refine ⟨fun h => ?_, ?_⟩
  · choose t ht using fun i => (h i).1
    choose u hu using fun i => (h i).2
    exact ⟨(t, u), Prod.ext (funext fun i => by simp [← ht]) (funext fun i => by simp [← hu])⟩
  · rintro ⟨t, rfl⟩ i
    simp

theorem w380078 (g : ℕ) (hk : 2 ≤ k) : w493923 g ≤ w019135 g k := by
  have h₁ : g.factorial ≤ (g + 1) ^ g :=
    (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left g.le_succ g)
  have h₂ : g + 2 ≤ 2 * 2 ^ g := by have := @Nat.lt_two_pow_self g; omega
  have h₃ : 2 ^ g * 2 ^ g ≤ ((16 * k) ^ 2) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  calc w493923 g = 16 * (g + 1) * (g.factorial * (2 ^ g * (g + 2))) := by
        rw [w493923, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ ≤ 16 * (g + 1) * ((g + 1) ^ g * (k * ((16 * k) ^ 2) ^ g)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
        ((Nat.mul_le_mul_left _ h₂).trans ((mul_left_comm _ _ _).trans_le (Nat.mul_le_mul hk h₃))))
    _ = _ := by
        rw [w019135, w100696, mul_pow (g + 1)]
        ring

theorem v219035 [NeZero M] {ζ : w687479} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : w687479 →+* ℂ, e ζ = w244397 (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (w244397 (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [w244397]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem w583316 (hM : M ≠ 0) (hN : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : w021954 Ω)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : v892385 (Fin g) N) :
    v779970 N Ω (v422919 M l) b = v493246 (w244397 (1 / M ^ 2)) (w071700 M Ω) l
      ((M / N) • w881019 b) := by
  obtain ⟨j, rfl⟩ := hN
  have N₀ := left_ne_zero_of_mul hM
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  rw [w113756 _ _ hM h, w944069 h, w881204,
    Nat.mul_div_cancel_left _ N₀.bot_lt, ← natCast_zsmul,
    v422919.eq_1 _ (_ • _), w896139, smul_smul, Nat.cast_mul, Int.cast_natCast, mul_inv,
      inv_mul_cancel_right₀ j₀]

theorem w313030.w551539 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) {R : Type} [CommRing R]
    [DecidableEq R]
    {φ : R →+* w687479} (hφ : Function.Injective φ) {ζ : R} {y : v892385 (Fin g) M →
      R} (h : w313030 ζ y) :
    v322236 (N := N) (M := M) (s := s) fun l b =>
      φ (v493246 ζ y (w881019 l) ((M / N) • w881019 b)) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have := NeZero.mk hM
  obtain ⟨e, he⟩ := v219035.1 ((h.w565431 hM).map_of_injective hφ)
  obtain ⟨Ω, w976298, κ, w568087, hκ⟩ := (w458158 hL h₄ (e := e.comp φ) (e.injective.comp hφ) he).1 h
  refine ⟨e, Ω, κ, w976298, w568087, fun l b => ?_⟩
  rw [w583316 hM hN w976298, hκ, w924032, ← he]
  exact congrArg _ (w328053 _ _ (e.comp φ) ζ y).symm

theorem w076268 [DecidableEq w687479] (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M)
    (hs : M ≤ s)
    {w : v892385 (Fin g) s → v892385 (Fin g) N → w687479} (h : v322236 (M := M) w) :
      ∃ (ζ : w687479) (y : v892385 (Fin g) M → w687479),
      ζ ^ (2 * M ^ 2) = 1 ∧ (∀ r, ∃ l b, y r = w l b) ∧ w313030 ζ y ∧
        ∀ l b, w l b = v493246 ζ y (w881019 l) ((M / N) • w881019 b) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  obtain ⟨e, Ω, κ, w976298, w568087, h⟩ := h
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = w244397 (1 / M ^ 2) := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot w687479 (2 * M ^ 2)
    obtain ⟨e', w681963⟩ := v219035.1 hη
    obtain ⟨n, -, hn⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one
      (w681963 ▸ (hη.map_of_injective e'.injective).pow_eq_one)
    exact ⟨η ^ n, (map_pow _ _ _).trans hn⟩
  let y (r : v892385 (Fin g) M) : w687479 :=
    w (fun i => (r.1 i).castLE hs, fun i => (r.2 i).castLE hs) 0
  have hy : w071700 M Ω = κ • (e ∘ y) := funext fun r => by
    refine Eq.trans ?_ (h _ 0)
    rw [w944069 w976298, show w680086 (0 : v892385 (Fin g) N) = 0 by
      ext <;> simp [w680086], w886934, w071700,
        w881204]
    rfl
  refine ⟨ζ, y, (v219035.2 ⟨e, hζ⟩).pow_eq_one, fun r => ⟨_, _, rfl⟩,
    (w458158 hL h₄ e.injective hζ).2 ⟨Ω, w976298, κ, w568087, hy⟩, fun l b =>
      e.injective (mul_left_cancel₀ w568087 ?_)⟩
  rw [← h, w583316 hM hN w976298, hy, w924032, w328053, hζ]

end w595962.w325710
