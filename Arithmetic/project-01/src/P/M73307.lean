import P.M29818

set_option autoImplicit false
noncomputable section
namespace w803620.w326230
open Submodule Set
open Fintype (card)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {y : σ → K} {D : σ → Derivation k K K} (w706332 : w015025) (w971534 : w387038 y D)
  {μ : ValuationSubring K → ℕ} {m m' : ℕ} {g g' : K}
include w706332 w971534
theorem w078504 (a : w141995 D μ m (fun _ => 1) g) (b : w141995 D μ m' (fun _ => 1) g') : w141995 D μ (m + m') (fun _ => 1) (g * g') := by
  simpa only [mul_one] using ((w706332 k K w971534.fg σ y D w971534 μ m _).2.2 g a).1 m' _ g' b
theorem w460052 {n n' : ℕ} (a : w141995 D (fun _ => max n 1) m (fun _ => 1) g) (h : n ≤ n') : w141995 D (fun _ => max n' 1) m (fun _ => 1) g :=
  ((w706332 k K w971534.fg σ y D w971534 _ m _).2.2 g a).2.1 _ _ fun _ => ⟨le_rfl, .inr ⟨by omega, by omega⟩⟩
theorem up (w840570 : w931621) (h : ∀ β ∈ insert 1 (range y), w141995 D μ m (fun _ => 1) (g * β ^ (2 * card σ))) : w141995 D μ (m + 1) (fun _ => 1) g := by
  have h1 : w141995 D μ m (fun O => (ht y O ^ (2 * card σ))⁻¹) g := fun O o π u => by
    obtain ⟨β, b, w277002, e⟩ := w549013 (b := y) (O := O)
    have := (h β b O o π u).smul (g' := (β ^ (2 * card σ))⁻¹) (γ' := (ht y O ^ (2 * card σ))⁻¹) (by rw [map_inv₀, map_pow, e, mul_one])
    rwa [mul_comm g, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ w277002)] at this
  have h2 := ((w706332 k K w971534.fg σ y D w971534 μ m _).2.2 g h1).1 1 _ 1 ((w706332 k K w971534.fg σ y D w971534 μ 1 _).2.1 1 fun O o => (w840570 k K w971534.fg σ y D w971534 O o).1)
  rw [mul_one] at h2
  exact fun O o π u => (h2 O o π u).mono (inv_mul_cancel₀ (pow_ne_zero _ (w414510 y O).ne')).le
theorem w692204 (w840570 : w931621) (m0 : 0 < m) {n M c : ℕ} {s : Fin n → K} {x : Fin M → K} {θ : K} (hs : ∀ i, w141995 D μ m (fun _ => 1) (s i) ∧ w345036 D m (s i)) (hx : ∀ i, θ * x i ∈ v657442 k s ^ c)
    (yx : insert 1 (range y) ⊆ range x) : (∀ a, ∀ g ∈ span k {θ ^ a} * v657442 k s * v657442 k x ^ a, w141995 D μ (m * (c * a + 1)) (fun _ => 1) g ∧ w345036 D (m * (c * a + 1)) g) ∧
      ∀ l c' j w, 2 * card σ * j + c' ≤ l → w = c * m * l + j → 0 < w → ∀ g ∈ span k {θ ^ l} * v657442 k x ^ c', w141995 D μ w (fun _ => 1) g ∧ w345036 D w g := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Submodule k K, ∀ w g, g ∈ U w ↔ w141995 D μ w (fun _ => 1) g ∧ w141995 D (fun _ => max w 1) w (fun _ => 1) g := by
    choose A hA using fun μ w => (w706332 k K w971534.fg σ y D w971534 μ w fun _ => 1).1
    exact ⟨fun w => A μ w ⊓ A (fun _ => max w 1) w, fun w g => mem_inf.trans (and_congr (hA _ _ _) (hA _ _ _))⟩
  have kl : ∀ w > 0, ∀ g, g ∈ U w ↔ w141995 D μ w (fun _ => 1) g ∧ w345036 D w g := fun w h g => by rw [hU, max_eq_left (show 1 ≤ w from h), w345036]
  have w222759 : ∀ {A B : Submodule k K} {w w'}, A ≤ U w → B ≤ U w' → A * B ≤ U (w + w') := fun p q => mul_le.2 fun a ha b hb =>
    (hU _ _).2 ⟨w078504 w706332 w971534 ((hU _ _).1 (p ha)).1 ((hU _ _).1 (q hb)).1,
      w078504 w706332 w971534 (w460052 w706332 w971534 ((hU _ _).1 (p ha)).2 (Nat.le_add_right _ _)) (w460052 w706332 w971534 ((hU _ _).1 (q hb)).2 (Nat.le_add_left _ _))⟩
  have w857491 : ∀ {A : Submodule k K} {w}, A ≤ U w → ∀ e, A ^ e ≤ U (e * w) := fun p e => by
    induction e with
    | zero =>
      have : ∀ μ, w141995 D μ 0 (fun _ => 1) 1 := fun μ => (w706332 k K w971534.fg σ y D w971534 μ 0 _).2.1 1 fun O _ => w622566.2 (map_one _).le
      rw [pow_zero, zero_mul]
      exact one_le.2 ((hU _ _).2 ⟨this _, this _⟩)
    | succ e ih => rw [pow_succ, Nat.succ_mul]; exact w222759 ih p
  have s1 : v657442 k s ≤ U m := span_le.2 (range_subset_iff.2 fun i => (kl m m0 _).2 (hs i))
  have x0 : ∀ β ∈ range x, θ * β ∈ U (c * m) := forall_mem_range.2 fun i => w857491 s1 c (hx i)
  have x1 : span k {θ} * v657442 k x ≤ U (c * m) := by
    rw [v657442, span_mul_span]
    exact span_le.2 (by rintro _ ⟨_, rfl, β, b, rfl⟩; exact x0 β b)
  have t1 : span k {θ} ≤ U (c * m) := (span_singleton_le_iff_mem _ _).2 (mul_one θ ▸ x0 1 (yx (.inl rfl)))
  have w609610 : ∀ e, span k {θ ^ e} = span k {θ} ^ e := fun e => by rw [span_pow, singleton_pow]
  have t2 : span k {θ} ^ (2 * card σ) ≤ U (2 * card σ * (c * m) + 1) := by
    have : ∀ β ∈ insert 1 (range y), θ ^ (2 * card σ) * β ^ (2 * card σ) ∈ U (2 * card σ * (c * m)) := fun β b => by
      rw [← mul_pow]
      exact w857491 le_rfl _ (pow_mem_pow _ (x0 β (yx b)) _)
    rw [← w609610, span_singleton_le_iff_mem, hU]
    exact ⟨up w706332 w971534 w840570 fun β b => ((hU _ _).1 (this β b)).1, up w706332 w971534 w840570 fun β b => w460052 w706332 w971534 ((hU _ _).1 (this β b)).2 (Nat.le_succ _)⟩
  refine ⟨fun a g h => (kl _ (Nat.mul_pos m0 (Nat.succ_pos _)) g).1 ?_, fun l c' j w hl e w579066 g h => (kl w w579066 g).1 ?_⟩
  · rw [w609610, show span k {θ} ^ a * v657442 k s * v657442 k x ^ a = v657442 k s * (span k {θ} * v657442 k x) ^ a by ring] at h
    exact (show m + a * (c * m) = m * (c * a + 1) by ring) ▸ w222759 s1 (w857491 x1 a) h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [w609610, show span k {θ} ^ (2 * card σ * j + c' + r) * v657442 k x ^ c' = span k {θ} ^ r * (span k {θ} ^ (2 * card σ)) ^ j * (span k {θ} * v657442 k x) ^ c' by ring] at h
    exact (show r * (c * m) + j * (2 * card σ * (c * m) + 1) + c' * (c * m) = w by rw [e]; ring) ▸ w222759 (w222759 (w857491 t1 r) (w857491 t2 j)) (w857491 x1 c') h
theorem w448229 (h : w269095 D μ) : ∃ m > 0, ∃ (n : ℕ) (s : Fin n → K), s ≠ 0 ∧ (∀ i, w141995 D μ m (fun _ => 1) (s i) ∧ w345036 D m (s i)) ∧ w194778 k (range s) := by
  obtain ⟨S, hS⟩ := w971534.fg
  obtain ⟨n, x, -, hx⟩ := (S.finite_toSet.insert 1).fin_param
  obtain ⟨m, m0, g, w586492, h⟩ := h n x
  obtain ⟨o, ho⟩ : 1 ∈ range x := hx.ge (.inl rfl)
  refine ⟨m, m0, n, fun i => g * x i, fun e => w586492 (by simpa [ho] using congrFun e o), fun i => h _ (.inr ⟨i, rfl⟩), top_unique (hS.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a p => ?_))⟩
  obtain ⟨i, rfl⟩ : a ∈ range x := hx.ge (.inr p)
  exact ⟨_, ⟨i, rfl⟩, _, ⟨o, rfl⟩, by simp only [ho, mul_one, mul_div_cancel_left₀ _ w586492]⟩
theorem w393216 (fin : w383877) {n : ℕ} {x : Fin n → K} (hx : ∀ O, w927134 k O → (∀ i, x i ∈ O) → μ O = 1) (m : ℕ) : ∃ V : Submodule k K, V.FG ∧ ∀ g, g ∈ V ↔ w141995 D μ m (fun _ => 1) g := by
  obtain ⟨V, hV⟩ := (w706332 k K w971534.fg σ y D w971534 μ m fun _ => 1).1
  obtain ⟨δ, d0, c, n, ν, h⟩ := fin k K w971534.fg σ y D w971534 _ x
  exact ⟨V, ((((fg_span ((finite_range y).insert 1)).pow (c * (m + m + 1))).mul (w346913 ν)).map (LinearMap.mulLeft k (δ ^ (m + m + 1))⁻¹)).of_le fun g p =>
    ⟨_, h m m g (by simpa only [one_mul] using ((w706332 k K w971534.fg σ y D w971534 μ m _).2.2 g ((hV g).1 p)).2.2 _ x hx), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩, hV⟩
omit w971534
variable {Ω R κ τ I : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] {ν : w236054 Ω R} {t : τ → Ω} {z : κ → R}
  [Algebra Ω K] [Fintype I] [DecidableEq I] {ι : I → R →ₐ[Ω] K} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω}
theorem w991274 {S : Set K} (h : ∀ f ∈ S, w122644 k ν t z ι m c b f) (p : g ∈ span k S) : w122644 k ν t z ι m c b g := fun D a => by
  obtain ⟨U, hU⟩ := (w706332 k K a.fg _ _ D a (ν I K ι) m fun O => ht (algebraMap Ω K ∘ b) O ^ c).1
  exact (hU g).1 (span_le.2 (fun f q => (hU f).2 (h f q D a)) p)
omit w706332 [CharZero k] in
theorem w262274 (h : w122644 k ν t z ι m c b g) (p : c ≤ c') (q : range b ⊆ range b') : w122644 k ν t z ι m c' b' g := fun D a O o π u =>
  (h D a O o π u).mono ((pow_le_pow_left' (w942054 (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (w017923 _ _) p))
end w803620.w326230
