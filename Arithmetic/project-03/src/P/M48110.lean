import P.M02351
import P.M63178

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private def v224228 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) := (l.1, (n : ℤ) • l.2)

private theorem w414888 (l m : (Fin g → ℤ) × (Fin g → ℤ)) : v224228 n (l + m) = v224228 n l + v224228 n m :=
  Prod.ext rfl (smul_add _ _ _)

private theorem w524734 (e : ℤ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : v224228 n (e • l) = e • v224228 n l :=
  Prod.ext rfl (smul_comm (n : ℤ) e l.2)

private theorem w804632 (z : Fin g → ℂ) (c : w935068 g M) :
    w600508 M n Ω z c = w264123 M Ω z (v224228 n (w561525.up c)) :=
  congrArg (w264123 M Ω z) (Prod.ext rfl (funext fun j => Nat.cast_mul n (c.2 j)))

private theorem w612840 (hM : M ≠ 0) (h : w421579 Ω) (z : Fin g → ℂ) (m : Fin g → ℤ)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w264123 M Ω (z + w443008 Ω (v422919 M ((M : ℤ) • (0, (M : ℤ) • m)))) l = w264123 M Ω z l := by
  have e : w040329 (v422919 M ((M : ℤ) • ((0 : Fin g → ℤ), (M : ℤ) • m))).1 = 0 := by
    funext j
    simp [w040329, v422919, w502884]
  rw [w617390 h, w561899 hM, e, dotProduct_smul, smul_eq_mul, ← mul_assoc (M : ℤ), ← sq,
    _root_.zpow_mul _ _ (l.1 ⬝ᵥ m), ← Nat.cast_pow (α := ℤ), (w444849 hM).zpow_eq_one]
  simp [w561525.w287139]

private theorem w464423 (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (hn : n.Coprime (M * k)) (h : w421579 Ω)
    {G : MvPolynomial (w935068 g M) ℂ} (hG : G.IsHomogeneous k)
    (e : ∀ a, eval (w600508 M n Ω (w443008 Ω (v422919 (M * k) (v224228 n a)))) G = 0) (z : Fin g → ℂ) :
    eval (w600508 M n Ω z) G = 0 := by
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)
  have hn' := hn.coprime_mul_right_right
  obtain ⟨σ, ε, -, -, -, hσ⟩ := w755088 (g := g) hM h₄ hn'
  have key (a) : ∃ d : ℂ, d ≠ 0 ∧ eval (w600508 M n Ω (w443008 Ω a)) G =
      d * eval (fun c => ε c * w855666 (σ c) * v779970 M Ω a (σ c)) G := by
    obtain ⟨d, d₀, hd⟩ := w637125 (M := M) h a
    refine ⟨_, pow_ne_zero k d₀, Eq.trans (congrArg (eval · G) (funext fun c => ?_))
      (w310208 hG d _)⟩
    rw [hσ _ _ _ h, hd, Pi.smul_apply, smul_eq_mul]
    ring
  have zero : (fun a => eval (fun c => ε c * w855666 (σ c) * v779970 M Ω a (σ c)) G) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (w884518.eval (w := 1) (fun c => (w884518.const (ε c * w855666 (σ c))).mul
      (w727009 h h₂ (σ c))) hG).w163248 h h₂ (mul_ne_zero hM hk) dvd_rfl o
    obtain ⟨d, d₀, hd⟩ := key (v422919 (M * k) l)
    refine mul_ne_zero d₀ hl (hd.symm.trans ?_)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (hn.mul_right hn')
    have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e₁ : v422919 (M * k) l =
        v422919 (M * k) (v224228 n (l.1, u • l.2)) + v422919 M ((M : ℤ) • (0, (M : ℤ) • v • l.2)) := by
      have e₂ : (u : ℝ) * n + v * (M * k * M) = 1 := by exact_mod_cast huv
      ext j
      · simp [v422919, w502884, v224228]
      · simp only [v422919, w502884, v224228, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        linear_combination -(l.2 j : ℝ) * e₂
    rw [e₁, w479325, ← e (l.1, u • l.2)]
    exact congrArg (eval · G) (funext fun c => w612840 hM h _ _ _)
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, -, hd⟩ := key a
  rw [hP, hd, congrFun zero a, Pi.zero_apply, mul_zero]

theorem w959208 (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (ζ : K) (y : w935068 g (M * k) → K) :
    ∃ x : (Fin g → ℤ) × (Fin g → ℤ) → w935068 g M → K, ∀ (s : K →+* ℂ) (n : ℕ) Ω, n.Coprime (M * k) →
      s ζ = ex (2 / (M * k : ℕ) ^ 2) ^ n → w421579 Ω → v760179 s y (w600508 (M * k) n Ω 0) →
        v760179 s (x 0) (w600508 M n Ω 0) ∧ ∀ G : MvPolynomial (w935068 g M) ℂ, G.IsHomogeneous k →
          ((∀ z, eval (w600508 M n Ω z) G = 0) ↔ ∀ a, eval (s ∘ x a) G = 0) := by
  have N₀ := mul_ne_zero hM hk
  have := NeZero.mk N₀
  choose r hr using w561525.v040221 (n := Fin g) (m := M * k)
  choose m hm using fun l => hr l 0
  replace hm (l) : l = w561525.up (r l) + ((M * k : ℕ) : ℤ) • m l := by
    simpa only [show w561525.up (0 : w529675 (Fin g) (M * k)) = 0 from rfl, zero_add] using hm l
  let Y (l) : K := ζ ^ (((M * k : ℕ) : ℤ) * ((w561525.up (r l)).1 ⬝ᵥ (m l).2)) * y (r l)
  refine ⟨fun a c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (w561525.up c).2)) * Y ((k : ℤ) • w561525.up c + a), ?_⟩
  rintro s n Ω hn hζ h ⟨κ, w568087, hκ⟩
  have hz (e : ℤ) : s (ζ ^ e) = ex (2 / (M * k : ℕ) ^ 2) ^ (n * e) := by
    rw [map_zpow₀, hζ, _root_.zpow_mul, zpow_natCast]
  have hY (l) : w264123 (M * k) Ω 0 (v224228 n l) = κ * s (Y l) := by
    rw [hm l, w414888, w524734, w561899 N₀, ← w804632, hκ, ← hm l, map_mul, hz,
      mul_left_comm κ]
    simp only [v224228, dotProduct_smul, smul_eq_mul, mul_left_comm (n : ℤ), Pi.smul_apply, Function.comp_apply]
  have hx (a) : v760179 s (fun c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (w561525.up c).2)) * Y ((k : ℤ) • w561525.up c + a))
      (w600508 M n Ω (w443008 Ω (v422919 (M * k) (v224228 n a)))) := by
    obtain ⟨u, hu⟩ : ∃ u, u = v422919 (M * k) (v224228 n a) := ⟨_, rfl⟩
    refine ⟨_, mul_ne_zero (w561525.w714227 (-(w040329 u.1 ⬝ᵥ (Ω *ᵥ w040329 u.1 + 2 • (0 + w040329 u.2))))) w568087, funext fun c => ?_⟩
    rw [w804632, ← w747289 hk, ← zero_add (w443008 Ω _), w617390 h, ← w524734,
      ← w414888, hY, Pi.smul_apply, Function.comp_apply, map_mul s (ζ ^ _) (Y _), hz, ← hu]
    simp only [v224228, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_neg]
    ring
  refine ⟨?_, fun G hG => ⟨fun e a => ?_, fun e => w464423 hM h₄ hk hn h hG fun a => ?_⟩⟩
  · simpa [v224228, v422919, Prod.mk_zero_zero, w561525.w488219, w443008,
      show w040329 (0 : Fin g → ℝ) = 0 from funext fun _ => Complex.ofReal_zero] using hx 0
  · obtain ⟨d, d₀, hd⟩ := hx a
    have := e (w443008 Ω (v422919 (M * k) (v224228 n a)))
    rwa [hd, w310208 hG, mul_eq_zero_iff_left (pow_ne_zero _ d₀)] at this
  · obtain ⟨d, -, hd⟩ := hx a
    rw [hd, w310208 hG, e, mul_zero]

end w595962
