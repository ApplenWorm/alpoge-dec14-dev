module
public import P.M90735
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset Real NumberField IsDedekindDomain Module w439130.V.w618655 Height w351061
open scoped Pointwise Classical

def w761328 : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s → w652399 ε (1 / 2 ^ (50 * s))

def w948506 (ε κ₁ K₁ : ℝ) : Prop := ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.w249543 → μ₂.w249543 →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.w987722 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.w987722 fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.w987722 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.w987722 fun ω => mu ω = l) →
  (μ₁.v227210 μ₂).w321621 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.w974530 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.w974530 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.w974530 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.w974530 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.v227210 μ₂).w987722 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.v227210 μ₂).v003468 W).w987722 (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.v359787 (fun ω => |(X ω : ℝ)|) + μ₂.v359787 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def v234420 : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s →
  w948506 ε (1 / 2 ^ (16000 * s ^ 2)) (2 ^ (16000 * s ^ 2))

def w644832 : Prop := ∀ (s : ℕ) (η : ℝ), η ≤ 1 → 1 ≤ η * s → ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (w403676.v656763 (A ×ˢ B ×ˢ C)).w974530 (fun ω => Quotient.mk (v447657 K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def w401329 : Prop := ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ₁ → 0 < K₁ → w948506 ε κ₁ K₁ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : v750023 K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → σ.w587621 P A B C ε κ R₀ →
    ∀ q ∈ σ.v761862 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.w608146 B C q Δ m K₁ κ₁

def w951215 : Prop := ∀ (t : ℕ) (ε κ : ℝ), 1 ≤ ε * t → 1 ≤ κ * t → w652399 ε κ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : v750023 K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ C → σ.w587621 P A B C ε κ R₀ → ∀ q ∈ σ.v761862 P C, ∀ (Δ : ℕ) (m : K → ℤ),
      σ.w608146 B C q Δ m t (1 / t) → 1 / 2 ^ 2 ^ (200 * t ^ 3) ≤ σ.w062294 B C q Δ R₀

def v141759 : Prop := ∀ n u R₀ : ℕ, w719260 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u → 1 ≤ R₀ →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
    2 ^ (u + 2) ^ 3 * (10 * R₀) ^ (10 * (n + 1)) ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) →
    (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) → v581810 K (1 / u) u R₀

def w620573 : Prop := w761328 → v234420 → w644832 → w401329 → w951215 → v141759

def w077733 : Prop := ∀ (r H : ℕ) (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, v818239 x ≤ H) → #U ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1))

def w838012 : Prop := ∀ (e m : ℕ) (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) → (#((Fintype.piFinset U).filter fun u => w536890 e u) : ℝ) * R ≤
    (2 ^ (e + 2) ^ (m + 2) : ℕ) * #(Fintype.piFinset U)

def w333657 : Prop := ∀ (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, v818239 (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * r ^ 2)

def v502187 (G : ℕ → ℕ) : Prop := ∀ (r k g : ℕ) (ε : ℝ), 3 * k + 2 ≤ g → r ≤ g → 3 ≤ ε * g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, v121985 q s = 0 ∧ ∀ j, v121985 q (u j) = 0) → v818239 s ≤ T → (∀ j, v818239 (u j) ≤ T) →
    ¬ w536890 (G g) (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (v121985 q (u j - 1)) : ℝ) * w370835 q) / finrank ℚ K ≤
        ∑ q ∈ S, w370835 q + (4 * r ^ 2 + 1) * T + ε * ∑ j, v818239 (u j) + (2 * r ^ 2 + 2 * k + G g)

def w795867 : Prop := w333657 → ∀ G : ℕ → ℕ, w526484 G → v502187 G

def w998884 (G : ℕ → ℕ) : Prop := ∀ u g : ℕ, 1 ≤ u → g = 2000 * u ^ 5 → g ≤ G g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ¬ v581810 K (1 / u) u (2 ^ (G g + 2) ^ g)

def w711341 : Prop := w077733 → w838012 → ∀ G, v502187 G → w998884 G

def v152670 : Prop := ∀ N₀ : ℕ → ℕ → ℕ, (∀ d n, 1 ≤ N₀ d n) → w227842 N₀ →
  w496674 fun h d n => (2 * N₀ d (h ^ 2 * (n + 1) - 1)) ^ h

def w988133 : Prop := (∀ j x y, x ≤ y → w719260 j x ≤ w719260 j y) ∧ (∀ j x, x ≤ w719260 j x) ∧
  (∀ d n u g : ℕ, u = w719260 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) → g = 2000 * u ^ 5 →
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (w719260 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      w719260 9 (10 ^ 9 * (n + 1) ^ 2 + d)) ∧
  ∀ h d n : ℕ, 2 ≤ h → (2 * w719260 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
    w719260 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

theorem w846923 (left : v141759) (w071617 : w988133) (telescope : v152670)
    (none : w998884 fun g => w719260 5 (10 ^ 8 * (g + 1) ^ 3)) : w159041 ∧ w906684 := by
  obtain ⟨mono, self, three, many⟩ := w071617
  have sp : w159041 := by
    intro d n F _ _ hF A B C N hA hB hC w372906 w547986 hAN hBN w226095 hN
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ : ∃ u, u = w719260 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = 2000 * u ^ 5 := ⟨_, rfl⟩
    have hd : 3 * 10 ^ 8 * (n + 1) ^ 2 + d ≤ u := hu ▸ self _ _
    have hn : 0 < (n + 1) ^ 2 := by positivity
    have hG : g ≤ w719260 5 (10 ^ 8 * (g + 1) ^ 3) :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 1); omega) (self _ _)
    have hu' : w719260 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u := (mono 3 _ _ (Nat.le_add_right _ d)).trans hu.ge
    exact none u g (by omega) hg hG F (by omega)
      (left n u _ hu' Nat.one_le_two_pow F (by omega) A B C N hA hB hC w372906 w547986
        hAN hBN w226095 ((three d n u g hu hg).trans hN) h.1 h.2)
  refine ⟨sp, fun h d n hh F _ _ hF A hA => (telescope _ (fun d n => ?_) sp h d n hh F hF A hA).trans ?_⟩
  · have hn : 0 < (n + 1) ^ 2 := by positivity
    exact le_trans (by omega) (self 9 (10 ^ 9 * (n + 1) ^ 2 + d))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast many h d n hh) (le_max_of_le_left (Nat.cast_nonneg _))

end w387988.w898504.w363232
