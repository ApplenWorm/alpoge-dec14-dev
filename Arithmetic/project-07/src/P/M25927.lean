module
public import P.M43705
import P.M99787

@[expose] public section

noncomputable section
namespace w387988.w897473.w446784
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section w597018
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure w125630 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (M n c : ℕ) (A : ℝ) where
  x : K
  b : Fin M → K
  T : Fin M → Fin M → Fin M → F[X]
  δ : Derivation F K K
  ε : F
  Q : F[X]
  e : Option (Fin M) → Fin M → F[X]
  indep : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0
  mul_eq : ∀ l l', b l * b l' = ∑ a, aeval x (T l l' a) * b a
  w381445 : δ x = algebraMap F K ε
  ε_eq : ε = 1 ∨ ε = -1
  w413064 : Q ≠ 0
  w314360 : ∀ i, aeval x Q * i.elim 1 (fun l => δ (b l)) = ∑ a, aeval x (e i a) * b a
  w846121 : ∀ l l' a, w479945 n (c * A) (T l l' a)
  w546645 : w479945 n (c * A) Q
  w246127 : ∀ i a, w479945 n (c * A) (e i a)

def w125630.v {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A) (i : Option (Fin M)) : K :=
  i.elim 1 fun l => 𝓒.δ (𝓒.b l)

def w341941 (M n c : ℕ) : ℕ := (M + n + c + 2) ^ 20


theorem w479945.w530200 {p : F[X]} {d d' β K K' k k' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : w479945 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (hK : K ≤ K') (hk : k ≤ k')
    (hβ : 1 ≤ β) : w479945 d' (((K' * β ^ k' : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast Nat.mul_le_mul hK (Nat.pow_le_pow_right hβ hk)

theorem w479945.w883154 {p p' : F[X]} {n β j j' K K' k : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hn : n ≤ β) (hβ : 1 ≤ β) (hp : w479945 (j * n) (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : w479945 (j' * n) (((K' * β ^ k : ℕ) : ℝ) * A) p') :
    w479945 ((j + j') * n) ((((j + j' + 1) * (K + K' + 1) * β ^ (k + 1) : ℕ) : ℝ) * A)
      (p * p') := by
  refine (w320166 hA hp hp').mono (by rw [add_mul])
    (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have w916578 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h1 : j * n + j' * n + 1 ≤ (j + j' + 1) * β := by nlinarith
  have h2 : K * β ^ k + K' * β ^ k + 1 ≤ (K + K' + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem w479945.w141262 {ι : Type} (s : Finset ι) (p : ι → F[X]) {d β K k : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hs : s.card ≤ β) (hβ : 1 ≤ β)
    (hp : ∀ i ∈ s, w479945 d (((K * β ^ k : ℕ) : ℝ) * A) (p i)) :
    w479945 d ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine (w488532 s p hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have w916578 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul hs h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem w479945.w970677 {p : F[X]} {n β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : n ≤ β)
    (hβ : 1 ≤ β) (hp : w479945 (1 * n) (((K * β ^ k : ℕ) : ℝ) * A) p) :
    w479945 (1 * n) ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (derivative p) := by
  refine (w928501 hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have w916578 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h1 : 1 * n ≤ β := by omega
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem w479945.w721997 {p p' : F[X]} {d β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hp : w479945 d (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : w479945 d (((K * β ^ k : ℕ) : ℝ) * A) p') :
    w479945 d ((((2 * K + 2) * β ^ k : ℕ) : ℝ) * A) (p - p') := by
  refine (w063542 hA hp hp').mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have w916578 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have : 2 * (K * β ^ k + 1) ≤ (2 * K + 2) * β ^ k := by nlinarith
  exact_mod_cast this

theorem w479945.w131230 {p : F[X]} {d d' β K k e : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : w479945 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (w759457 : k ≤ e)
    (hK : K ≤ 3 ^ (e - k)) (hβ : 3 ≤ β) : w479945 d' (((β ^ e : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h1 : K ≤ β ^ (e - k) := hK.trans (Nat.pow_le_pow_left hβ _)
  have h2 : K * β ^ k ≤ β ^ (e - k) * β ^ k := Nat.mul_le_mul_right _ h1
  rw [← pow_add, Nat.sub_add_cancel w759457] at h2
  exact_mod_cast h2

theorem w479945.w428553 {p : F[X]} {d : ℕ} {h : ℝ} {ε : F} (hε : ε = 1 ∨ ε = -1)
    (hp : w479945 d h p) : w479945 d h (C ε * p) := by
  rcases hε with rfl | rfl
  · simpa using hp
  · simpa using w547466 hp

theorem w986320.mono {x : K} {M : ℕ} {b : Fin M → K} {n n' : ℕ} {h h' : ℝ} {ι : Type}
    [Fintype ι] {v : ι → K} {f : K} (hs : w986320 F x b n h v f) (hn : n ≤ n') (hh : h ≤ h') :
    w986320 F x b n' h' v f := by
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, fun l i => ⟨(hc l i).1.trans hn, fun j => ((hc l i).2 j).trans hh⟩, rfl⟩

def w125630.w926895 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A) (i : Option (Fin M))
    (l a : Fin M) : F[X] := ∑ a', 𝓒.e i a' * 𝓒.T l a' a

theorem w125630.w090138 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (i : Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = ∑ a, aeval 𝓒.x (𝓒.w926895 i l a) * 𝓒.b a := by
  have he : aeval 𝓒.x 𝓒.Q * 𝓒.v i = ∑ a, aeval 𝓒.x (𝓒.e i a) * 𝓒.b a := 𝓒.w314360 i
  calc aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = 𝓒.b l * (aeval 𝓒.x 𝓒.Q * 𝓒.v i) := by ring
    _ = ∑ a', aeval 𝓒.x (𝓒.e i a') * (𝓒.b l * 𝓒.b a') := by
        rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a', ∑ a, aeval 𝓒.x (𝓒.e i a') * aeval 𝓒.x (𝓒.T l a' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, aeval 𝓒.x (𝓒.w926895 i l a) * 𝓒.b a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [w125630.w926895, map_sum, map_mul, Finset.sum_mul]

def w125630.v791119 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A) (P : Fin M → F[X])
    (i : Option (Fin M)) (a : Fin M) : F[X] := ∑ a₁, P a₁ * 𝓒.w926895 i a₁ a

theorem w125630.v200390 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (P : Fin M → F[X]) (i : Option (Fin M)) :
    aeval 𝓒.x 𝓒.Q * ((∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.v791119 P i a) * 𝓒.b a := by
  calc _ = ∑ a₁, aeval 𝓒.x (P a₁) * (aeval 𝓒.x 𝓒.Q * (𝓒.b a₁ * 𝓒.v i)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, ∑ a, aeval 𝓒.x (P a₁) * aeval 𝓒.x (𝓒.w926895 i a₁ a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [𝓒.w090138, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [w125630.v791119, map_sum, map_mul, Finset.sum_mul]

def w125630.w209888 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) : Fin M → F[X] :=
  𝓒.v791119 (𝓒.v791119 (𝓒.w926895 i.1 l) i.2.1) i.2.2

theorem w125630.w153948 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (𝓒.b l * w849192 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.w209888 i l a) * 𝓒.b a := by
  rw [w125630.w209888, ← 𝓒.v200390, ← 𝓒.v200390, ← 𝓒.w090138]
  simp only [w849192, map_mul]; ring

def w125630.w503079 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (P : Fin M → F[X]) (a : Fin M) : F[X] :=
  C 𝓒.ε * (𝓒.Q * derivative (P a) - derivative 𝓒.Q * P a) + ∑ l, P l * 𝓒.e (some l) a

theorem w125630.w044233 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (σ : K) (P : Fin M → F[X]) (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q) * 𝓒.δ σ = ∑ a, aeval 𝓒.x (𝓒.w503079 P a) * 𝓒.b a := by
  have hd : ∀ p : F[X], 𝓒.δ (aeval 𝓒.x p) = aeval 𝓒.x (derivative p) * algebraMap F K 𝓒.ε := by
    intro p; rw [Derivation.map_aeval, 𝓒.w381445, smul_eq_mul]
  have he : ∀ l, aeval 𝓒.x 𝓒.Q * 𝓒.δ (𝓒.b l) = ∑ a, aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a :=
    fun l => 𝓒.w314360 (some l)
  have h1 := congrArg 𝓒.δ hσ
  simp only [Derivation.leibniz, map_sum, smul_eq_mul, hd] at h1
  have hs1 : ∑ a, (aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) +
      𝓒.b a * (aeval 𝓒.x (derivative (P a)) * algebraMap F K 𝓒.ε)) =
      (∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a)) +
        (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) * algebraMap F K 𝓒.ε := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1] at h1
  have hl : ∀ l, aeval 𝓒.x 𝓒.Q * (aeval 𝓒.x (P l) * 𝓒.δ (𝓒.b l)) =
      ∑ a, aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a := by
    intro l
    rw [mul_left_comm, he l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ a, aeval 𝓒.x (𝓒.w503079 P a) * 𝓒.b a =
      algebraMap F K 𝓒.ε * aeval 𝓒.x 𝓒.Q * (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) -
        algebraMap F K 𝓒.ε * aeval 𝓒.x (derivative 𝓒.Q) * (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) +
        aeval 𝓒.x 𝓒.Q * ∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) := by
    rw [Finset.mul_sum (a := aeval 𝓒.x 𝓒.Q), Finset.sum_congr rfl fun l _ => hl l,
      Finset.sum_comm (f := fun l a => aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w125630.w503079, map_add, map_mul, map_sub, map_sum, aeval_C]
    rw [add_mul, Finset.sum_mul]
    ring
  rw [hR, map_mul]
  linear_combination aeval 𝓒.x 𝓒.Q * h1 -
    (aeval 𝓒.x (derivative 𝓒.Q) * algebraMap F K 𝓒.ε) * hσ

def w125630.w438611 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  ∑ l, ∑ l', P l * P' l' * 𝓒.T l l' a

theorem w125630.w088054 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (P P' : Fin M → F[X]) :
    (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * (∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) =
      ∑ a, aeval 𝓒.x (𝓒.w438611 P P' a) * 𝓒.b a := by
  calc _ = ∑ l, ∑ l', aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * (𝓒.b l * 𝓒.b l') := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ l', ∑ a,
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ a, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ l, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_comm
    _ = _ := by simp only [w125630.w438611, map_sum, map_mul, Finset.sum_mul]

def w125630.w847898 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  𝓒.w438611 P (𝓒.w503079 P') a - 𝓒.w438611 P' (𝓒.w503079 P) a

theorem w125630.w531329 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (σ σ' : K) (P P' : Fin M → F[X])
    (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a)
    (hσ' : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) =
      ∑ a, aeval 𝓒.x (𝓒.w847898 P P' a) * 𝓒.b a := by
  have e1 := 𝓒.w088054 P (𝓒.w503079 P')
  have e2 := 𝓒.w088054 P' (𝓒.w503079 P)
  rw [← hσ, ← 𝓒.w044233 σ' P' hσ'] at e1
  rw [← hσ', ← 𝓒.w044233 σ P hσ] at e2
  simp only [w125630.w847898, map_sub, sub_mul, Finset.sum_sub_distrib, ← e1, ← e2,
    map_mul]
  ring

theorem w479945.w517696 {p : F[X]} {n c β : ℕ} {A : ℝ} (hA : 1 ≤ A) (hc : c ≤ β)
    (hp : w479945 n (c * A) p) : w479945 (1 * n) (((1 * β ^ 1 : ℕ) : ℝ) * A) p :=
  hp.mono (by omega) (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using hc))
    (by linarith))

theorem w125630.w275794 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A) (hA : 1 ≤ A)
    (i : Option (Fin M)) (l a : Fin M) :
    w479945 (2 * n) (((10 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.w926895 i l a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have h := w479945.w141262 (β := M + n + c + 2) Finset.univ
    (fun a' => 𝓒.e i a' * 𝓒.T l a' a) hA (by simp; omega) hβ
    (fun a' _ => w479945.w883154 hA (by omega) hβ ((𝓒.w246127 i a').w517696 hA (by omega))
      ((𝓒.w846121 l a' a).w517696 hA (by omega)))
  exact h.w530200 hA (by omega) (by norm_num) (by norm_num) hβ

theorem w125630.w740101 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A) (hA : 1 ≤ A)
    {P : Fin M → F[X]} {j K k : ℕ} (hk : 3 ≤ k)
    (hP : ∀ a, w479945 (j * n) (((K * (M + n + c + 2) ^ k : ℕ) : ℝ) * A) (P a))
    (i : Option (Fin M)) (a : Fin M) :
    w479945 ((j + 2) * n)
      (((((j + 2 + 1) * (K + 10 + 1) + 1) * (M + n + c + 2) ^ (k + 1 + 1) : ℕ) : ℝ) * A)
      (𝓒.v791119 P i a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  exact w479945.w141262 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
    (fun a₁ _ => w479945.w883154 hA (by omega) hβ (hP a₁)
      ((𝓒.w275794 hA i a₁ a).w530200 hA le_rfl le_rfl hk hβ))

theorem w125630.w103169 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (hA : 1 ≤ A) {P : Fin M → F[X]} (hP : ∀ a, w479945 n (c * A) (P a)) (a : Fin M) :
    w479945 (2 * n) (((54 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.w503079 P a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hP1 := fun a => (hP a).w517696 hA hc
  have w413276 := 𝓒.w546645.w517696 hA hc
  have w565278 := w413276.w530200 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have w260135 := (hP1 a).w530200 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have w237790 := ((hP1 a).w970677 hA hn hβ).w530200 hA le_rfl (le_refl 2) (le_refl 2) hβ
  have w926911 := (w413276.w970677 hA hn hβ).w530200 hA le_rfl (le_refl 2) (le_refl 2) hβ
  have m1 := (w479945.w883154 hA hn hβ w565278 w237790).w530200 hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have w066881 := (w479945.w883154 hA hn hβ w926911 w260135).w530200 hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have A1 := w479945.w428553 𝓒.ε_eq (w479945.w721997 hA hβ m1 w066881)
  have A2 := (w479945.w141262 (β := M + n + c + 2) Finset.univ
    (fun l => P l * 𝓒.e (some l) a) hA (by simp; omega) hβ
    (fun l _ => w479945.w883154 hA hn hβ (hP1 l)
      ((𝓒.w246127 (some l) a).w517696 hA hc))).w530200 hA (d' := 2 * n) (K' := 12 * 2 + 2)
        (k' := 3) (by omega) (by norm_num) (by norm_num) hβ
  have h := w479945.w721997 hA hβ A1 (w547466 A2)
  simp only [w125630.w503079]
  rw [← sub_neg_eq_add]
  exact h.w530200 hA le_rfl (by norm_num) le_rfl hβ

theorem w125630.w923355 {M n c : ℕ} {A : ℝ} (𝓒 : w125630 F K M n c A)
    (hA : 1 ≤ A) {P P' : Fin M → F[X]} (hP : ∀ a, w479945 n (c * A) (P a))
    (hP' : ∀ a, w479945 n (c * A) (P' a)) (a : Fin M) :
    w479945 (4 * n) (((2266 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A) (𝓒.w847898 P P' a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hmul : ∀ {R R' : Fin M → F[X]}, (∀ a, w479945 n (c * A) (R a)) →
      (∀ a, w479945 n (c * A) (R' a)) →
      w479945 (4 * n) (((1132 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A)
        (𝓒.w438611 R (𝓒.w503079 R') a) := by
    intro R R' hR hR'
    have h := w479945.w141262 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
      (fun l _ => w479945.w141262 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
        (fun l' _ => w479945.w883154 hA hn hβ
          ((w479945.w883154 hA hn hβ
            (((hR l).w517696 hA hc).w530200 hA le_rfl (le_refl 1) (show 1 ≤ 3 by norm_num) hβ)
            (𝓒.w103169 hA hR' l')).w530200 hA (d' := 3 * n) (K' := 224) (k' := 4)
              (by omega) (by norm_num) (by norm_num) hβ)
          (((𝓒.w846121 l l' a).w517696 hA hc).w530200 hA le_rfl (le_refl 1)
            (show 1 ≤ 4 by norm_num) hβ)))
    exact h.w530200 hA (by omega) (by norm_num) (by norm_num) hβ
  exact (w479945.w721997 hA hβ (hmul hP hP') (hmul hP' hP)).w530200 hA le_rfl (by norm_num)
    le_rfl hβ

theorem w324638 {S c' Z : ℕ} {A : ℝ} (hA : 1 ≤ A) (hS : S ≤ Z + 2) (hc : c' ≤ Z) :
    ((S ^ S : ℕ) : ℝ) * (1 + (c' : ℝ) * A) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + (Z : ℝ) * A) := by
  have h1 : S ^ S ≤ (Z + 2) ^ (Z + 2) :=
    (Nat.pow_le_pow_left hS S).trans (Nat.pow_le_pow_right (by omega) hS)
  have h2 : (c' : ℝ) * A ≤ (Z : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  have h3 : (0 : ℝ) ≤ (c' : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity)

theorem w593833 {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (w877520 : 3 ≤ β) :
    2 * (2 * n) ≤ β ^ 20 ∧
      M * (3 * (2 * n) + 1) + M * (M + 1) * (2 * (2 * n) + 1) + 2 ≤ β ^ 20 + 2 ∧
      β ^ 6 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have w299581 : 32 ≤ β ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left w877520 17)
  have w512847 : 32 * β ^ 3 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 3) w299581
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 3 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 3 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (2 * n) + 1) ≤ β * (7 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * (M + 1) * (2 * (2 * n) + 1) ≤ β * β * (5 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM) (by omega)
  have h3 : β * β * (5 * β) = 5 * β ^ 3 := by ring
  have h4 : β * (7 * β) = 7 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem w377128 {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (w877520 : 3 ≤ β) :
    2 * (6 * n) ≤ β ^ 20 ∧
      M * (3 * (6 * n) + 1) + M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) + 2 ≤
        β ^ 20 + 2 ∧ β ^ 15 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have w147580 : 32 ≤ β ^ 15 := le_trans (by norm_num) (Nat.pow_le_pow_left w877520 15)
  have w512847 : 32 * β ^ 5 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 5) w147580
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 5 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 5 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (6 * n) + 1) ≤ β * (19 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) ≤
      β * (β * (β * β)) * (13 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hM (Nat.mul_le_mul hM hM)))
      (by omega)
  have h3 : β * (β * (β * β)) * (13 * β) = 13 * β ^ 5 := by ring
  have h4 : β * (19 * β) = 19 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem w125630.w337415 (hS : w545693) {M n c : ℕ} {A : ℝ}
    (𝓒 : w125630 F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ : K) (w324714 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (w324714 a) * 𝓒.b a)
    (w240261 : ∀ a, w479945 n (c * A) (w324714 a)) (hex : ∃ n' h', w986320 F 𝓒.x 𝓒.b n' h' 𝓒.v σ) :
    w986320 F 𝓒.x 𝓒.b (w341941 M n c)
      ((((w341941 M n c + 2) ^ (w341941 M n c + 2) : ℕ) : ℝ) *
        (1 + w341941 M n c * A)) 𝓒.v σ := by
  have w877520 : 3 ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have hgl := w254049 hS 𝓒.x 𝓒.b 𝓒.indep hM 𝓒.v none rfl σ 𝓒.Q 𝓒.w413064 𝓒.w926895 w324714 (2 * n)
    ((M + n + c + 2) ^ 6) A hA
    ((𝓒.w546645.w517696 hA hc).w131230 hA (by omega) (by norm_num) (by norm_num) w877520)
    (fun i l a => (𝓒.w275794 hA i l a).w131230 hA le_rfl (by norm_num) (by norm_num) w877520)
    (fun a => ((w240261 a).w517696 hA hc).w131230 hA (by omega) (by norm_num) (by norm_num) w877520)
    𝓒.w090138 hfσ ⟨C', hfC⟩
  obtain ⟨hd, hs, w911673⟩ := w593833 (M := M) (n := n) (β := M + n + c + 2) (by omega) (by omega)
    w877520
  refine hgl.mono hd (w324638 hA ?_ w911673)
  simpa only [Fintype.card_option, Fintype.card_fin, w341941] using hs

theorem w125630.w561830 (hS : w545693) {M n c : ℕ} {A : ℝ}
    (𝓒 : w125630 F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ σ' : K) (w324714 w983283 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (w324714 a) * 𝓒.b a)
    (w688302 : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (w983283 a) * 𝓒.b a)
    (w240261 : ∀ a, w479945 n (c * A) (w324714 a)) (hsz' : ∀ a, w479945 n (c * A) (w983283 a))
    (hex : ∃ n' h', w986320 F 𝓒.x 𝓒.b n' h' (w849192 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ)) :
    w986320 F 𝓒.x 𝓒.b (w341941 M n c)
      ((((w341941 M n c + 2) ^ (w341941 M n c + 2) : ℕ) : ℝ) *
        (1 + w341941 M n c * A)) (w849192 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) := by
  have w877520 : 3 ≤ M + n + c + 2 := by omega
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have w087246 := 𝓒.w546645.w517696 hA hc
  have w105579 := (w479945.w883154 hA hn hβ w087246 w087246).w530200 hA (d' := 2 * n) (K' := 9) (k' := 2)
    (by omega) (by norm_num) (by norm_num) hβ
  have w358612 := w479945.w883154 hA hn hβ w105579
    (w087246.w530200 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ)
  have w303042 : ∀ i l a, w479945 (6 * n) ((((M + n + c + 2) ^ 15 : ℕ) : ℝ) * A) (𝓒.w209888 i l a) := by
    intro i l a
    have s2 := 𝓒.w740101 hA (le_refl 3) (fun a => 𝓒.w275794 hA i.1 l a) i.2.1
    have w624511 := 𝓒.w740101 hA (by norm_num) s2 i.2.2 a
    exact w624511.w131230 hA (by omega) (by norm_num) (by norm_num) w877520
  have hgl := w254049 hS 𝓒.x 𝓒.b 𝓒.indep hM (w849192 𝓒.v) (none, none, none)
    (by simp [w849192, w125630.v]) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) (𝓒.Q * 𝓒.Q * 𝓒.Q)
    (mul_ne_zero (mul_ne_zero 𝓒.w413064 𝓒.w413064) 𝓒.w413064) 𝓒.w209888 (𝓒.w847898 w324714 w983283) (6 * n)
    ((M + n + c + 2) ^ 15) A hA
    (w358612.w131230 hA (by omega) (by norm_num) (by norm_num) w877520) w303042
    (fun a => (𝓒.w923355 hA w240261 hsz' a).w131230 hA (by omega) (by norm_num)
      (by norm_num) w877520)
    𝓒.w153948 (𝓒.w531329 σ σ' w324714 w983283 hfσ w688302) ⟨C', hfC⟩
  obtain ⟨hd, hs, w147580⟩ := w377128 (M := M) (n := n) (β := M + n + c + 2) (by omega)
    (by omega) w877520
  refine hgl.mono hd (w324638 hA ?_ w147580)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, w341941] using hs

end w597018

end w387988.w897473.w446784
