module

public import P.M53389
public import P.M76655
public import P.M23593
public import P.M99251
public import P.M90386
public import P.M12954
public import P.M43624
public import P.M16567
public import P.M63565
public import P.M71572
public import P.M87397

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
namespace w765895
open w357961 w357961.w080701 w903466 w904492

theorem w159896 {t G e M Λ A K R : ℝ} {c' m : ℕ} (ht : 100 ≤ t) (hG : t ≤ G) (he : 0 < e)
    (w681963 : e ≤ 1 / t) (hM : t ≤ M) (w671926 : 0 ≤ A) (hA : A ≤ M ^ 2) (hK0 : 0 ≤ K) (hK : K ≤ M ^ 61) (w221876 : 0 ≤ R)
    (hR : R ≤ 7 * M ^ 6) (hm : 10 * c' + 670 ≤ m) (w453616 : (G / e) ^ 20 ≤ Λ) (w099661 : M ^ (2 * m) ≤ Λ) :
    ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10 ≤ Λ := by
  have hM1 : 1 ≤ M := by linarith
  have w736210 : 0 ≤ G := by linarith
  have hP : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => pow_le_pow_right₀ hM1 h
  have w406952 : 0 ≤ M ^ (c' + 6) := by positivity
  have w298543 : 1 ≤ M ^ (c' + 6) := one_le_pow₀ hM1
  have hb1 : M ^ 2 ≤ M ^ (c' + 6) := hP (by omega)
  have hb2 : M ^ 6 ≤ M ^ (c' + 6) := hP (by omega)
  have w924906 : M ^ c' ≤ M ^ (c' + 6) := hP (by omega)
  have w342257 : t ^ 2 + 100 ≤ 2 * M ^ 2 := by nlinarith
  have hS : (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 ≤ 13 * G * M ^ (c' + 6) := by
    have h1 : A * G ≤ G * M ^ (c' + 6) := by
      have := mul_le_mul_of_nonneg_left (hA.trans hb1) w736210
      linarith [mul_comm A G]
    have h2 : R ≤ 7 * G * M ^ (c' + 6) := by nlinarith
    have h3 : M ^ c' ≤ G * M ^ (c' + 6) := by nlinarith
    have h4 : t ^ 2 + 100 ≤ 2 * G * M ^ (c' + 6) := by nlinarith
    nlinarith
  have hK2 : K + 2 ≤ 3 * M ^ 61 := by
    have : 1 ≤ M ^ 61 := one_le_pow₀ hM1
    linarith
  have w457274 : 0 ≤ (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 := by positivity
  have hX : (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) ≤ 39 * G * M ^ (c' + 67) := by
    calc (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)
        ≤ (3 * M ^ 61) * (13 * G * M ^ (c' + 6)) := mul_le_mul hK2 hS w457274 (by positivity)
      _ = 39 * G * M ^ (c' + 67) := by ring
  have w966046 : 0 ≤ (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) := by positivity
  have hte : t ≤ 1 / e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left w681963 (by linarith : (0 : ℝ) ≤ t)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have w728164 : (39 : ℝ) * G ≤ G / e := by
    rw [div_eq_mul_one_div]
    nlinarith
  have hQ : (39 * G * M ^ (c' + 67)) ^ 10 ≤ (G / e) ^ 10 * M ^ m := by
    calc (39 * G * M ^ (c' + 67)) ^ 10 = (39 * G) ^ 10 * M ^ (10 * c' + 670) := by ring
      _ ≤ (G / e) ^ 10 * M ^ m :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) w728164 10) (hP hm) (by positivity) (by positivity)
  have w437587 : 0 ≤ Λ := le_trans (by positivity) w453616
  have w917828 : (G / e) ^ 10 * M ^ m ≤ Λ := by
    have hsq : ((G / e) ^ 10 * M ^ m) ^ 2 ≤ Λ ^ 2 := by
      calc ((G / e) ^ 10 * M ^ m) ^ 2 = (G / e) ^ 20 * M ^ (2 * m) := by ring
        _ ≤ Λ * Λ := mul_le_mul w453616 w099661 (by positivity) w437587
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero w437587 hsq
  calc ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10
      ≤ (39 * G * M ^ (c' + 67)) ^ 10 := pow_le_pow_left₀ w966046 hX 10
    _ ≤ Λ := hQ.trans w917828

theorem w171861 {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have w038255 : 1 ≤ t := by linarith
  have w352159 : 1 ≤ t ^ 61 := one_le_pow₀ w038255
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith
  have w760889 : 10000 ≤ t ^ 129 := by
    have : t ^ 2 ≤ t ^ 129 := pow_le_pow_right₀ w038255 (by norm_num)
    nlinarith
  have w809885 : t ^ 190 = t ^ 61 * t ^ 129 := by ring
  have w505876 : 0 < t ^ 190 := by positivity
  have hA : (K + 1) * (t ^ 190)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ w505876, w809885]
    nlinarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w641205 : 0 ≤ t ^ 185 := by positivity
  have w799423 : t ^ 187 = t ^ 185 * t ^ 2 := by ring
  have w570746 : (K + 1) ^ 3 ≤ (2 * t ^ 61) ^ 3 := pow_le_pow_left₀ (by linarith) hK1 3
  have hB : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have heq : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) = 4 * (K + 1) ^ 3 * (t ^ 2 + 1) / Λ := by ring
    rw [heq, div_le_iff₀ w437587]
    have w342257 : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
    have w376869 : (2 * t ^ 61) ^ 3 = 8 * t ^ 183 := by ring
    have hX : 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 64 * t ^ 185 := by
      calc 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 4 * (8 * t ^ 183) * (2 * t ^ 2) := by
            apply mul_le_mul (by nlinarith) w342257 (by positivity) (by positivity)
        _ = 64 * t ^ 185 := by ring
    have w654578 : 10000 ≤ t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem w709483 {t C τ e : ℝ} (ht : 100 ≤ t) (w819175 : 0 ≤ C) (hC : C ≤ t) (w551961 : 0 ≤ τ) (hτ : τ ≤ (e / t) ^ 4)
    (he : 0 < e) (w681963 : e ≤ 1 / t) : 8 * C * (τ / 4) ≤ 1 / 2 := by
  have w846707 : 0 < t := by linarith
  set s := e / t with hs
  have hs0 : 0 ≤ s := by positivity
  have w082701 : t * s = e := by rw [hs]; field_simp
  have hinv : 1 / t ≤ 1 / 100 := by
    rw [div_le_div_iff₀ w846707 (by norm_num)]; linarith
  have hts' : t * s ≤ 1 / 100 := by linarith
  have hs1 : s ≤ 1 := by
    have : s ≤ t * s := by nlinarith
    linarith
  have w874173 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have w863140 : C * τ ≤ t * s ^ 4 := mul_le_mul hC hτ w551961 w846707.le
  have : t * s ^ 4 = (t * s) * s ^ 3 := by ring
  have h2 : t * s ^ 4 ≤ 1 / 100 := by
    rw [this]
    calc t * s * s ^ 3 ≤ (1 / 100) * 1 := mul_le_mul hts' w874173 (by positivity) (by norm_num)
      _ = 1 / 100 := by ring
  nlinarith

theorem w339656 (w : w178017) (sc : w816080) (g : w566519) {c' k : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, w849085 sc.n (a α)) {w056814 lo hi : ℝ} {N : ℕ} [NeZero N] {X : w131897 → ZMod N}
    {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (w340002 β)] {U : ∀ β, w131897 → ZMod (w340002 β)}
    (hT : 100 ≤ sc.T) (w369552 : sc.T ^ (100 * c' + 10000) ≤ g.β)
    (w554453 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ) (w124344 : g.β ≤ w056814) (w158036 : w056814 ≤ g.β * sc.T ^ 2)
    (w785646 : hi ≤ g.β * sc.T ^ 2) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (w077616 : (k : ℝ) ≤ sc.T ^ 61) (w809222 : 3 ≤ k) {b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (w860044 : b = w056814.toNNReal • a) (hb : ∀ α, w849085 sc.n (b α))
    (w295423 : ∀ α m μ, (b α m μ : ℝ) ≤ g.β * sc.T ^ 2) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (w884369 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ)) (w517172 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T)
    (w671189 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (w202613 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    {V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ} (w693917 : V none = w136914 X) (hVU : ∀ β, V (some β) = w136914 (U β))
    (w455506 : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 (sc.τ / 4) E V)
    {cN : Fin k → ℤ} (w985009 : Function.Injective cN) (w013583 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2)
    (D : w904492.v999155 w.A.M k) {R₀ : ℕ} (w218164 : R₀ = ⌈2 * w056814 * sc.T ^ 4⌉₊ + 4) (w105040 : ∀ v, D.g v = w320320 (cN v))
    (w054985 : ∀ v, D.R v = R₀) (hfin : ∀ v, w.A.w152852 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ c')
    (w833458 : ∀ v, sc.ω.w953472 (sc.T ^ 190)⁻¹ fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w098394 (sc.τ / 4) E V → dist (w.A.w420401 P (D.z v))
        (w.v896483 P sc.n b (w026286 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹)
    (u₁ : ℤ) (V₁ : w131897 → ℤ) (y : w.A.M.F) (hu₁ : Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T) (w297258 : ∀ v, cN v ≠ u₁)
    (w968356 : sc.ω.w953472 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁))
    (hV₁ : Loc V₁) (w723623 : v780494 (fun ω => V₁ ω ≠ w136914 X ω + u₁ * w136914 (U (.inr j)) ω) ≤ sc.τ / 4)
    (hy : w.w937997 sc a (fun α => α.elim V₁ fun β => w136914 (U β)) y) :
    dist ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u₁ : ℚ), 1)).w219048) (w056814.toNNReal • y) ≤
      3 * (g.β * (sc.T ^ 190)⁻¹ + w056814 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w414016 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w369552
  have w847779 : 0 ≤ w056814 := by linarith
  have w015969 : (1 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith
  obtain ⟨hy0, hyA, w167360⟩ := w054970 w sc hst hy w847779
  have w437587 : 0 < sc.ω.Λ := sc.ω.w077387
  have hε0 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by positivity
  have w316566 : 0 ≤ (sc.T ^ 190)⁻¹ := by positivity
  have hG : sc.T ≤ sc.G := sc.w935568
  have w736210 : 0 ≤ sc.G := by linarith
  have w467323 : 0 ≤ w056814 * sc.G := mul_nonneg w847779 w736210
  have hM : sc.T ≤ g.β * sc.T := by nlinarith
  have w406952 : 0 ≤ (g.β * sc.T) ^ c' := by positivity
  have w551961 : 0 ≤ sc.τ := sc.w282656.le
  have w609081 : sc.T ^ 187 ≤ sc.ω.Λ := by
    refine le_trans ?_ w554453
    calc sc.T ^ 187 ≤ sc.T ^ (100 * c' + 10000) := pow_le_pow_right₀ w857782 (by omega)
      _ ≤ (g.β * sc.T) ^ (100 * c' + 10000) := pow_le_pow_left₀ (by linarith) hM _
  have hR₀ : (R₀ : ℝ) ≤ 7 * (g.β * sc.T) ^ 6 := by
    have hc : ((⌈2 * w056814 * sc.T ^ 4⌉₊ : ℕ) : ℝ) < 2 * w056814 * sc.T ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have w911673 : w056814 * sc.T ^ 4 ≤ (g.β * sc.T) ^ 6 := by
      have w991805 : g.β ≤ g.β ^ 6 := le_self_pow₀ w195375 (by norm_num)
      calc w056814 * sc.T ^ 4 ≤ (g.β * sc.T ^ 2) * sc.T ^ 4 := mul_le_mul_of_nonneg_right w158036 (by positivity)
        _ = g.β * sc.T ^ 6 := by ring
        _ ≤ g.β ^ 6 * sc.T ^ 6 := mul_le_mul_of_nonneg_right w991805 (by positivity)
        _ = (g.β * sc.T) ^ 6 := by ring
    have h1 : (1 : ℝ) ≤ (g.β * sc.T) ^ 6 := one_le_pow₀ (by linarith)
    rw [w218164]
    push_cast
    linarith
  have w142391 : (((k : ℝ) + 2) * ((w056814 * sc.G + R₀ + (g.β * sc.T) ^ c') + (w056814 * sc.G + (g.β * sc.T) ^ c') +
      sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ := by
    refine w159896 (t := sc.T) (M := g.β * sc.T) (m := 50 * c' + 5000) hT hG sc.w126749 sc.w174030 hM w847779
      ?_ (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) hR₀ (by omega) sc.w659948 ?_
    · calc w056814 ≤ g.β * sc.T ^ 2 := w158036
        _ ≤ g.β ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by norm_num)) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    · exact w077616.trans (pow_le_pow_left₀ (by linarith) hM _)
    · rw [show 2 * (50 * c' + 5000) = 100 * c' + 10000 by ring]
      exact w554453
  have w790689 : (fun α => Option.elim α V₁ fun β => V (some β)) = fun α => α.elim V₁ fun β => w136914 (U β) := by
    funext α
    cases α with
    | none => rfl
    | some β => exact hVU β
  have hx : sc.ω.w953472 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w098394 sc.τ E' (fun α => Option.elim α V₁ fun β => V (some β)) →
        dist (w.A.w420401 P (w056814.toNNReal • y)) (w.v896483 P sc.n b E') ≤ w056814 * sc.e := by
    rw [w790689, w860044]
    exact w167360
  have w521405 : v780494 (fun ω => V₁ ω ≠ V none ω + u₁ * V (some (.inr j)) ω) ≤ sc.τ / 4 := by
    rw [w693917, hVU]
    exact w723623
  have w944431 : (1 : ℝ) ≤ sc.T ^ 2 := le_trans w857782 w414016
  have w168476 : 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ ≤
      (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := le_add_of_nonneg_left w316566
  have w007199 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right hε0
  have w666257 : ∀ v, (D.R v : ℝ) ≤ w056814 * sc.G + R₀ + (g.β * sc.T) ^ c' := fun v => by
    rw [w054985 v]; linarith only [w467323, w406952]
  have w675665 : ∀ v, w.d.D (D.z v) ≤ w056814 * sc.G + (g.β * sc.T) ^ c' := fun v => by
    linarith only [hD v, w467323]
  have hτ' : 2 * (sc.τ / 4) + sc.τ / 4 ≤ sc.τ := by linarith only [w551961]
  have w682388 : 0 ≤ sc.τ / 4 := by linarith only [w551961]
  have w180920 : w056814 * sc.G ≤ w056814 * sc.G + R₀ + (g.β * sc.T) ^ c' := by
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith only [w406952, this]
  have hAB : w056814 * sc.G ≤ w056814 * sc.G + (g.β * sc.T) ^ c' := le_add_of_nonneg_right w406952
  have w616657 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ g.β * sc.T ^ 2 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ :=
    fun m μ hd => ⟨((w202613 m μ hd).1.2).trans w785646, (w202613 m μ hd).2⟩
  have hn2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T ^ 2 := fun P hP => (w517172 P hP).trans w414016
  have w736155 := v052466.w953472.mono _ w968356 w168476 fun P _ hP => hP
  have w178908 := fun v => v052466.w953472.mono _ (w833458 v) w007199 fun P _ hP => hP
  have w165899 := w178017.v090508.mono w hyA w180920 hAB le_rfl
  have w531659 := w171861 hT (Nat.cast_nonneg _) w077616 w609081
  have w240723 := w709483 hT (Nat.cast_nonneg _) hcard w551961 sc.w840497 sc.w126749 sc.w174030
  exact w449256 w w944431 hn2 j (hcard.trans w414016) b hb w015969 w295423 hsupp w884369 w671189 w809222 w616657 V w455506 w058702 cN w985009
    u₁ w297258 w013583 (hu₁.trans w414016) w736155 D w105040 w666257 hfin w675665 w178908 hV₁ w521405 hτ' hy0 w165899 hx w531659 w682388 w240723 w142391

theorem w840249 {T β w056814 e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (w847779 : 0 ≤ w056814) (w158036 : w056814 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ w056814 * e ∧ w056814 * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * w056814 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w321437 : T ^ 200 ≤ β := le_trans (pow_le_pow_right₀ w857782 hc) hβ
  have h1 : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ w857782
  have w814361 : 0 < β := by linarith
  have w224057 : T ^ 12 ≤ T ^ c := pow_le_pow_right₀ w857782 (by omega)
  refine ⟨by positivity, mul_nonneg w847779 he0.le, ?_, by positivity, ?_, ?_, ?_, ?_, w321437⟩
  · calc w056814 * e ≤ (β * T ^ 2) * (T ^ 12)⁻¹ :=
          mul_le_mul w158036 (he.trans (inv_anti₀ (by positivity) w224057)) he0.le (by positivity)
      _ = β / T ^ 10 := by field_simp
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))) w814361.le
  · have hc1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * w056814 * T ^ 4)
    have h4 : w056814 * T ^ 4 ≤ β * T ^ 6 := by
      calc w056814 * T ^ 4 ≤ β * T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right w158036 (by positivity)
        _ = β * T ^ 6 := by ring
    have w911673 : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ w857782 (by norm_num))
    have h5 : 5 ≤ β * T ^ 6 := by nlinarith
    push_cast
    linarith
  · have w532320 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    rw [div_le_div_iff₀ w532320 (by positivity)]
    have w022138 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))
    have w264636 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have w216720 : 0 ≤ T ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left w022138 (mul_nonneg w814361.le w216720), mul_le_mul_of_nonneg_left hk w814361.le]
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ w857782 (by omega)) hβ

end w765895
end w883580
