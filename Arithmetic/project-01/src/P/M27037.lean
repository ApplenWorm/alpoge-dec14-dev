import P.M55342
import P.M94629
import P.M86282
import P.M43867
import P.M79231
import P.M15991
import P.M48451

namespace w595962

open w807688 w242173.K Height Module

def w660788 (b k : ℕ) : ℕ := 16 * k * w100696 b (16 * k) * k

def w419404 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ w100696 b (16 * k)) ^ 2 *
    (w764789 B (w100696 b (16 * k) * w764789 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + w100696 b (16 * k) + w764789 B B * n + n

theorem w860312 {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) : w100696 g N ≤ w100696 b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : w870640} [NumberField K]

theorem w709096 (e : w340002 →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : w807688.v050344 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K w340002)).range := by
  obtain ⟨w, rfl⟩ := w673185 e hz
  refine ⟨⟨w, v790910.w985020 fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := w239205.T.w141057 e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem w772629 (i : K →+* ℂ) {H : ℕ} (hK : finrank ℚ K ≤ H) {x : K} (hx : logHeight₁ x ≤ H) :
    w990486 (3 ^ H) (w227343 ((3 ^ H * 3 ^ H) ^ 3 ^ H * 2 ^ 3 ^ H * (3 ^ H) ^ 3 ^ H) (3 ^ H + 1)) x := by
  have h3 : H ≤ 3 ^ H := (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨l, hl, l₀, e⟩ := w474886 i (x := x) (hK.trans h3) (by
    rw [mulHeight₁_eq_mulHeight]
    exact w741426 (logHeight₁_eq_logHeight x ▸ hx))
  refine ⟨hx.trans (Nat.cast_le.2 h3), l, hl, l₀, i.injective (((map_zero i).trans e.symm).trans ?_).symm⟩
  clear hl l₀ e
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem w683817.v372544.w540575 (frames : w506796) (linear : v314152) {A : w589644 K} {e : w340002 →+* ℂ}
    {g k b n B : ℕ} {F : w683817 A e g} {X : v748001 g k _ _} (cover : F.v372544 X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.v149832 (w660788 g k) B ω)
    (low : ∀ b, X.w773997 (w660788 g k) B (c • X.v414582 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (w660788 g k • x) = 0 → σ (c * X.v414582 b x) = c * X.v414582 b x) :
    w811898 (w419404 b n k B) (logHeight₁ · ≤ w419404 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : w660788 g k ≠ 0 := by
    unfold w660788 w100696
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := v748001.w401965 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.w039242
  obtain ⟨A', ch, iso, origin, points⟩ := w144128 frames linear cover s model fun i => (hψ i).w363672
  have zero : X.map (w660788 g k • 0) = 0 := by simp
  choose o ho using fun i => w709096 (K := K) e ((hψ i).low 0 zero).v021012 fun σ => by
    simpa using s.w192247 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := w860312 (N := 16 * k) (by omega) hg
  have value (v : (Fin (w100696 g (16 * k)) → Fin m) → K) (y : Fin m → w340002) :
      e (∑ μ, (v μ : w340002) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K w340002) (v μ) * ∏ j, (e ∘ y) (μ j) := by simp
  refine w811898.w206666 ⟨m, by unfold w419404; omega, w100696 g (16 * k),
    by unfold w419404; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K w340002) (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ w419404 b n k B}, origin _ (funext ho), fun i => ?_, fun _ w573381 => w573381.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off => ?_⟩)⟩ iso
  · refine (w623600.w443546 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (w764789 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, w419404]
    omega
  · rintro ⟨z, a, hz⟩ v w573381
    obtain ⟨P, hP⟩ := X.w499241.w867373
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, w573381.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.w261796 s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, w573381⟩ := s.w366776 M₀ dvd_rfl h hψ (e.comp (algebraMap K w340002))
      (fun _ => w709096 e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ => (w573381 μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, w419404, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold w764789
      gcongr

attribute [local irreducible] Computable in
theorem w450516 {b k B : ℕ → ℕ} (hb : Computable b) (hk : Computable k) (hB : Computable B) :
    Computable fun n => w419404 (b n) n (k n) (B n) := by
  obtain ⟨r, hr, e⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ n, r n = w100696 (b n) (16 * k n) :=
    ⟨_, by unfold w100696; fun_prop, fun _ => rfl⟩
  obtain ⟨t, ht, e'⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ n, t n = w764789 (B n) (B n) :=
    ⟨_, by unfold w764789; fun_prop, fun _ => rfl⟩
  simp only [w419404, ← e, ← e']
  unfold w764789
  fun_prop

attribute [local irreducible] Computable in
theorem w265275 {β : ℕ → ℕ} (hβ : Computable β) (frames : w506796) (linear : v314152)
    (covers : v665085 β) (w569673 : w894579 β) : w816734 β := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, w569673⟩ := w569673
  have h₁ : Computable fun n => w660788 (β n) (k n).factorial := by
    unfold w660788 w100696
    fun_prop
  have h₂ : Computable fun n => B n (w660788 (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨H, hH, eq⟩ : ∃ H : ℕ → ℕ, Computable H ∧
      ∀ n, H n = w419404 (β n) n (k n).factorial (B n (w660788 (β n) (k n).factorial)) :=
    ⟨_, w450516 hβ (by fun_prop) h₂, fun _ => rfl⟩
  have h₃ : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, h₃, w935250.comp h₃, fun n K _ A d₁ d₂ hK good => ?_⟩
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := w569673 n (w660788 (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (w660788 (dim A) (k n).factorial) X (by unfold w660788 w100696; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (w860312 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  have h3 : H n ≤ 3 ^ H n := (Nat.lt_pow_self (by norm_num)).le
  have w439389 {x : K} := w772629 (H := H n) (x := x) (e.comp (algebraMap K w340002))
    (hK.1.trans (eq n ▸ Nat.le_add_left _ _))
  obtain ⟨m, hm, d, hd, ch, o, S, s₁, s₂, s₃, s₄⟩ := eq n ▸ cover.w540575 frames linear d₂ hK.1 c₀ h low
  exact ⟨m, hm.trans h3, d, hd.trans h3, ch, o, S, s₁, fun i => w439389 (s₂ i), fun Q hQ μ => w439389 (s₃ Q hQ μ), s₄⟩

end w595962
