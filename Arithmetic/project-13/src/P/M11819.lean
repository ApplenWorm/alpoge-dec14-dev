import P.M93706
import P.M30497
import P.M01148

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace w072739
open w439130.V.v801307.w468141

variable {p : ℕ} [Fact p.Prime]

theorem w786542 {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    w199037 p (fun _ : ι => n) (w702044 p) (X l) ∈ w271546 p _ (w702044 p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using w094907 (p := p) (K := w702044 p) m
      (X l : MvPolynomial ι (w702044 p)) 1 1 zero_le_one
    fun _ _ => le_rfl

theorem w119474 {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (v608917 p))
    (hN : den.totalDegree ≤ N) :
    (w092630 p (w702044 p) (w317477 p (fun _ : α => n) (w702044 p)) den).coeff 0 ^ p ^ (n - 1) ∈
      w271546 p (fun _ : α => n) (w702044 p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := w244309 (p := p) (K := w702044 p) m (id : α → α) den
  rw [rename_id, w567809] at h
  rw [Nat.add_sub_cancel, w092630, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine w439130.V.v801307.w338814.w282860
      (w094907 (p := p) (K := w702044 p) m
    (map (w280455 (w702044 p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (w889084 _ den).trans hN

theorem w329335 {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : w007973 (w702044 p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ w271546 p _ (w702044 p) 1 c) : A ∈ w271546 p _ (w702044 p) ω (t₀ * c) := by
  refine w606670.2 fun a ha => (w946431 hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w606670.1 h a ha) h₀)
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

end w072739

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

open w439130.w966260.w249689 (w500730 w375598 w860551)
open w439130.V.v801307.w338814 (w282860 w300165)

private theorem w609400 {w : ℝ} : ∀ {L : ℕ} (x : Fin L → w007973 (w702044 p) D.n (α ⊕ β)),
    (∀ i, D.w032541 (x i) ∈ D.v814383 w) → D.w032541 (∏ i, x i) ∈ D.v814383 (L * w)
  | 0, _, _ => by simpa using D.w913935
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.v199028 (le_of_eq (by push_cast; ring))
        (D.w775845 _ _ (Submodule.mul_mem_mul (hx 0)
      (w609400 (fun i => x i.succ) fun i => hx i.succ)))

private theorem w176378 {M : Submodule (w702044 p) D.Field} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.v814383 a)
    (hy : y ∈ D.v814383 b) : x * y ∈ M * D.v814383 (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.w775845 a b) : _ ≤ _) h

private theorem w206687 {M : Submodule (w702044 p) D.Field} {m : ℕ} {a b : ℝ}
    {x y : D.Field}
    (hx : x ∈ M * D.v814383 a) (hy : y ∈ M ^ m * D.v814383 b) : x * y ∈ M ^ (m + 1) * D.v814383 (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.w775845 a b) : _ ≤ _) h

private theorem w722330 {M : Submodule (w702044 p) D.Field} {c : ℝ} (h : M ≤ D.v814383 c) :
    ∀ m : ℕ, M ^ m ≤ D.v814383 (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.w913935
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (w722330 h m) h).trans ((D.w775845 _ _).trans
      (D.v199028 (le_of_eq (by push_cast; ring))))

private theorem w572795 (M : Submodule (w702044 p) D.Field) {k w : ℝ} (u : w007973 (w702044 p) D.n (α ⊕ β))
    (hu : u ∈ w271546 p _ (w702044 p) 1 1) : ∀ (L : ℕ) (r v : Fin L → w007973 (w702044 p) D.n (α ⊕ β)),
    (∀ i, r i ∈ w271546 p _ (w702044 p) 1 k) → (∀ i, v i ∈ w271546 p _ (w702044 p) 1 (k + 1)) →
    (∀ i, D.w032541 (u * r i + v i) ∈ D.v814383 w) → (∀ i, D.w032541 (u * r i) ∈ D.v814383 w) →
    (∀ i, D.w032541 (v i) ∈ M * D.v814383 w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ w271546 p _ (w702044 p) 1 (L * (k + 1) - e),
      D.w032541 (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.v814383 (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, w860551 (by simp), by simp⟩
  | succ L ih =>
    intro r v hr w573381 hx w860678 w230514 e m h
    have hx' : ∀ i, u * r i + v i ∈ w271546 p _ (w702044 p) 1 (k + 1) := fun i =>
      add_mem (w282860 (w294710 hu (hr i)) (by linarith)) (w573381 i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := w300165 (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.w609400 _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => w573381 _)
      (fun i => hx _) (fun i => w860678 _) (fun i => w230514 _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => w573381 _)
      (fun i => hx _) (fun i => w860678 _) (fun i => w230514 _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact w282860 (w294710 (hr 0) hW₁) (by push_cast; linarith)
    · exact w282860 (w294710 (w573381 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.w032541 _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.v199028 (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.w176378 h₁ (w860678 0))
    · rw [map_mul D.w032541 (v 0)]
      exact (mul_le_mul' le_rfl (D.v199028 (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.w206687 (w230514 0) h₂)

private theorem w849280 {n N T c w858269 : ℕ} (hT : 1 ≤ T) (hB0 : w858269 ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * w858269 * N ≤ (n * N + 1) * T ∧
      n * T - n * w858269 + (n * w858269 + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * w858269) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have w018205 : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have w324854 : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * w858269 ≤ n * T := Nat.mul_le_mul_left _ hB0
  have w517172 : n * T ≤ n * X := Nat.mul_le_mul_left _ w018205
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * w858269 * N ≤ X := by
    calc n * w858269 * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have hn2 : n * (2 * X - 1) ≤ 2 * (n * X) := by
    rw [Nat.mul_sub, mul_one]
    have : n * (2 * X) = 2 * (n * X) := by ring
    omega
  have hcc : 16 * (s * X) ≤ c * c := by
    have := Nat.mul_le_mul (show 4 * X ≤ c by omega) (show 4 * s ≤ c by omega)
    nlinarith
  have w967063 : X ≤ s * X := Nat.le_mul_of_pos_left _ hs1
  have w665134 : (n * T - n * w858269) * N ≤ X := by
    calc (n * T - n * w858269) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩

private theorem w507638 (𝒞 : ℕ → Submodule (w702044 p) D.Field)
    (h𝒞 : D.w779231 𝒞) {a : ℕ}
    (ha : a < D.len) (w062250 : D.w576900 𝒞 a) {d : ℕ} (hd : d ≤ D.w184295)
    {A : w007973 (w702044 p) D.n (α ⊕ β)}
    (hA : A ∈ w271546 p _ (w702044 p) 1 d)
    (hy : D.w032541 A ∈ (𝒞 a ⊔ D.v064536) ^ ((D.H + 2) ^ a) * D.v814383 (D.w810337 a)) :
    D.w091450 (D.T A) ∈ D.w767405 (3 * a + 1) := by
  have hn := D.w054410
  have w275348 := D.w572395 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨w858269, hB0⟩ : ∃ w858269, w858269 = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.w810337 a := ⟨_, rfl⟩
  have w759115 : w858269 ≤ D.w184295 := by rw [hB0]; have := D.w825157 ha.le; omega
  have htop : 1 ≤ D.w184295 := by
    have : 0 < D.w184295 := by unfold w184295 v225305; positivity
    omega
  have hc := D.w853265
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, w131366, hK1, hK2⟩ := w849280 htop w759115 hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.w184295 := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN w131366 hK1 hK2
  have w043090 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.w724485
  have w789912 : D.w184295 ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have w136310 : 𝒞 a ≤ D.v814383 D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have w844260 : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have w624311 : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have w672165 : 𝒞 a ⊔ D.v064536 ≤ D.v814383 ((D.N + 1) * D.k : ℕ) :=
    sup_le (w136310.trans (D.v199028 w844260)) (D.w080048.trans (D.v199028 w624311))
  have w310462 : D.w032541 A ∈ D.v814383 w858269 := by
    have := (mul_le_mul' (D.w722330 w672165 _) le_rfl : _ ≤ _) hy
    exact D.v199028 (le_of_eq (by rw [hB0]; push_cast; ring)) (D.w775845 _ _ this)
  obtain ⟨w828684, w307765, w156655⟩ := D.w125096 w310462
  have w742601 : D.n * w858269 ≤ D.w657352 := Nat.mul_le_mul_left _ w759115
  have w592256 := D.transfer (b := b) (e := D.n * w858269) hb1 (hbc.trans (by nlinarith [w043090])) heN
    (w282860 hA (by exact_mod_cast hd.trans w789912))
    (w282860 w307765 (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ w759115)) w156655.symm
  have hQ := w062250 _ hy (w828684 * D.w691975 ^ (D.w657352 - D.n * w858269)) (by
    rw [map_mul, w156655, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' w742601, pow_add]
    ring)
  have w546845 : D.w799342 D.w691975 ∈ w271546 p _ (w702044 p) 1 D.N :=
    (D.w572395 _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact w072739.w119474 hn D.den D.w827875)
  have hE : D.w799342 D.w691975 ^ ((D.w657352 - D.n * w858269) + (D.n * w858269 + D.n * (2 * b - 1))) *
      D.w091450 (D.T A) ∈ (D.w767405 (3 * a) ⊔ D.w175660) * w271546 p _ (w702044 p) 1
          ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.w799342 D.w691975 ^ ((D.w657352 - D.n * w858269) + (D.n * w858269 + D.n * (2 * b - 1))) *
        D.w091450 (D.T A) = (D.w799342 D.w691975 ^ (D.n * w858269 + D.n * (2 * b - 1)) * D.w091450
            (D.T A) -
          D.w799342 D.w691975 ^ (D.n * (2 * b)) * D.w799342 w828684) * D.w799342
              D.w691975 ^ (D.w657352 - D.n * w858269) +
        D.w799342 (w828684 * D.w691975 ^ (D.w657352 - D.n * w858269)) * D.w799342
            D.w691975 ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (w500730 le_sup_right ?_
      (w439130.V.v801307.w338814.w413573 w592256 (w539713 w546845 _)))
      (w500730 le_rfl ?_ (w439130.V.v801307.w338814.w413573 hQ
          (w539713 w546845 _)))
    · rw [w657352]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.w184295 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 :=
        Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.w091450 (D.T A) ∈ w271546 p _ (w702044 p) 1 D.c := by
    have h1 := D.w073507 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine w282860 (w275348.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have w190944 : D.w091450 (D.T A) ∈ w271546 p _ (w702044 p) D.τ D.c := by
    have h0 := w072739.w329335 (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t)
        (fun l => (D.w270539 _).2) hA
    have h1 := D.w073507 (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.w270539 _) h0
    refine w282860 (w275348.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1) := by
        have : D.w184295 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 :=
            Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.w427541 (j := 3 * a) (by omega)
      (by rw [w657352]; exact w131366) le_rfl hBc w190944 hE

theorem w720948 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) {a : ℕ}
    (ha : a < D.len)
    (w062250 : D.w576900 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → w007973 (w702044 p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ w271546 p _ (w702044 p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ w271546 p _ (w702044 p) 1 D.k ∧
      R i ∈ w271546 p _ (w702044 p) 1 D.k ∧
      D.w032541 (P i - w397321 p (w702044 p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.v064536) * D.v814383 D.k) :
    D.w091450 (D.T (∏ i, P i)) ∈ D.w767405 (3 * a + 2) := by
  have hn := D.w054410
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have w275348 := D.w572395 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.v225305 ∧ (D.N + 1) * D.k ≤ D.v225305 ∧ (D.N + 1) * (D.k + 1) ≤ D.v225305 := by
    unfold v225305
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _),
        Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have w635146 : L * D.v225305 ≤ D.w810337 a := by
    have h1 := D.w295890 ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.v225305 ≤ D.v225305 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have w473490 := D.w825157 ha.le
  have w336794 : L * (D.k + 1) ≤ D.w184295 := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.w184295 + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.w853265
    have : D.w184295 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 :=
        Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) *
        (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have w043090 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.w724485
  obtain ⟨ub, w108786⟩ : ∃ ub, ub = w397321 p (w702044 p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← w108786] at hP
  have w168831 : ub ∈ w271546 p _ (w702044 p) 1 1 := by
    rw [w108786, w439130.V.v801307.w468141.w264736]
    exact w072739.w786542 hn _
  have w055269 : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [w108786, w439130.V.v801307.w338814.w687279, ← map_pow, D.w194135]
  have w107439 : D.w091450 ub = w199037 p _ (w702044 p) (X (D.v485645 (3 * a + 1))) := by
    have w618899 : D.v485645 (3 * a + 1) = .inl (.inl (D.u a)) := by
      simp only [v485645, h31, h3a, ↓reduceIte]
    rw [w618899, w108786, w439130.V.v801307.w468141.w264736, w091450, w275348.2.2.2.1, rename_X]
  have w368782 : D.v814383 D.k ≤ D.v814383 D.v225305 :=
      D.v199028 (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : w007973 (w702044 p) D.n (α ⊕ β)}, A ∈ w271546 p _ (w702044 p) 1 c → (D.N + 1) * c ≤
      D.v225305 →
      D.w032541 A ∈ D.v814383 D.v225305 := fun hA w351557 =>
    D.v199028 (by exact_mod_cast w351557) (D.w688276 hA)
  have w860678 : ∀ i, ub * R i ∈ w271546 p _ (w702044 p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    w282860 (w294710 w168831 (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.w572795 (𝒞 a ⊔ D.v064536) (k := D.k) (w := D.v225305) ub w168831 _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (w282860 (hP i).2.1 (by linarith))
        (w282860 (w860678 i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (w860678 i) hw.2.2) (fun i => (mul_le_mul' le_rfl w368782 : _ ≤ _) (hP i).2.2.2) e
        ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have w646408 : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have w526915 : A ∈ w271546 p _ (w702044 p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (w282860 (w300165 _ fun i => (hP i).2.1)
        (by rw [← hL]; exact w646408))
      (w282860 (w294710 (w539713 w168831 e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.w507638 𝒞 h𝒞 ha w062250 w336794 w526915
    ((mul_le_mul' le_rfl (D.v199028 (by rw [← hL]; exact_mod_cast w635146)) : _ ≤ _) hdiff)
  have w443195 : ∀ x, x ∈ w271546 p _ (w702044 p) 1 D.k' → x ∈ w271546 p _ (w702044 p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (w702044 p) {w199037 p _ (w702044 p) (X (D.v485645 (3 * a + 1))) ^ D.w986759 (3 * a + 1)} ⊔
          D.w175660 ⊔
        D.w767405 (3 * a + 1)) * w271546 p _ (w702044 p) 1 D.k' → x ∈ D.w767405 (3 * a + 2) := by
    intro x h1 h2 h3
    unfold w767405 w793878
    exact w439130.w966260.w249689.w444601 h1 h2 fun _ => h3
  have w795580 : ∀ {d : ℝ} {F : w007973 (w702044 p) D.n (α ⊕ β)}, F ∈ w271546 p _ (w702044 p) 1 d → d ≤ D.w184295 →
      D.w091450 (D.T F) ∈ w271546 p _ (w702044 p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.w073507 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine w282860 (w275348.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.w184295 + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans w043090
    push_cast at this ⊢
    linarith
  refine w443195 _ (w795580 (w300165 _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.w184295 := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans w336794
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.w073507 (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.w270539 _)
      (w300165 _ fun i => (hP i).1)
    refine w282860 (w275348.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, w055269, map_add, map_mul, map_pow, w107439,
      show D.w986759 (3 * a + 1) = e by simp only [w986759, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (w795580 hW ?_)) (w375598 (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.w184295 := by exact_mod_cast w336794
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end v999155
end w439130.w078010.w044297

end

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

private theorem w425929 {r w : D.Field} (hr : r ∈ D.v064536)
    (hw : w ∈ D.v814383 D.w184295) :
    ∃ Q : w007973 (w702044 p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.w691975 ^ D.w657352 * (r * w) ∧
      D.w799342 Q ∈ (D.w767405 0 ⊔ D.w175660) * w271546 p _ (w702044 p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.w184295 ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.w184295 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 := by
      calc (D.n * D.N + 1) * D.w184295 = 1 * ((D.n * D.N + 1) * D.w184295) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.w184295) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.w853265)
  have w058584 : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.w184295 := by
      have hw : D.k ≤ D.v225305 := by
        unfold v225305
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold w184295
      calc D.k ≤ D.v225305 := hw
        _ ≤ 2 * D.v225305 := by omega
        _ ≤ 2 * D.v225305 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.w184295 ≤ (D.n * D.N + 1) * D.w184295 := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.w724485)))
  obtain ⟨Z, -, w509380, w512847⟩ := D.w131308 hr w058584
  obtain ⟨O, hO, w455965⟩ := D.w125096 hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, w509380, w455965, w657352]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right w512847) ?_
  have w494166 : D.w799342 O ∈ w271546 p _ (w702044 p) 1 ((D.n * D.N + 1) * D.w184295 : ℕ) :=
    ((D.w572395 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine w439130.V.v801307.w338814.w282860 w494166 ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem w115460 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) : D.w576900 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.v814383 (D.w810337 0) ≤ D.v814383 D.w184295 :=
    D.v199028 (by
      exact_mod_cast Nat.le_of_add_right_le (D.w825157 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : w007973 (w702044 p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.w691975 ^ D.w657352 * y ∧
      D.w799342 Q' ∈ (D.w767405 0 ⊔ D.w175660) * w271546 p _ (w702044 p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.w425929 hr (hle hw)) ?_
    rintro x z ⟨w430436, hx, hQx⟩ ⟨w196408, hz, hQz⟩
    exact ⟨w430436 + w196408, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (w007973 (w702044 p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end v999155
end w439130.w078010.w044297

end
