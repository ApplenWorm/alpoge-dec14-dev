module
public import P.M91130
public import P.M95805
public import P.M70062
public import P.M39592
public import P.M83513
public import P.M01033
public import P.M67785
public import P.M23067

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216

theorem w415031 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080)
    (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N], ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (w536022 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : w536022 κ m, w.w514595 sc Q ((w891380 η m α.2).w321324 h η),
          Le (w870006 𝓔 N Q) (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w204465 (w := w) 𝓔 N (w964453 h) R)
            (δ * Real.sqrt (Fintype.card (w536022 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ cs ≤ N →
          ((w779472 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 hS.w623496 kl kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
          Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N (w964453 h) R) (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)) e₁) →
      v974137 (w204465 (w := w) 𝓔 N (w964453 h) R) S Λ e → v542217 (w204465 (w := w) 𝓔 N (w964453 h) R) R' D o →
      w648824.w974681 sc (fun α : w536022 κ m => (w240087 η m α.2).w321324 h η) (w257361 (w := w) 𝓔 N (w964453 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + w648824.v670591 sc 9) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ cs ≤ N →
          ((w779472 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 hS.w623496 kl kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
            Le w961946 (w257361 (w := w) 𝓔 N (w964453 h) R) (w889322.v361912 fun α => (ζ α).tow889322) (e₁ + w648824.v670591 sc 9)) ∧
        v974137 (w257361 (w := w) 𝓔 N (w964453 h) R) S (Λ + 2) (e + w648824.v670591 sc 9) ∧
        v542217 (w257361 (w := w) 𝓔 N (w964453 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨a₀, hA⟩ := w265753.w965272 hH
  obtain ⟨u₀, hU⟩ := w265753.w275537 hH
  obtain ⟨r₀, w126389⟩ := w265753.w133562 hH
  refine ⟨max a₀ (max u₀ r₀), fun ce hce w779472 cs => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA ce (le_of_max_le_left hce) w779472 cs
  obtain ⟨C₂, c₂, h₂⟩ := hU ce (le_of_max_le_left (le_of_max_le_right hce)) w779472 cs
  obtain ⟨C₃, c₃, h₃⟩ := w126389 ce (le_of_max_le_right (le_of_max_le_right hce)) w779472 cs
  refine ⟨max C₁ (max C₂ C₃), max c₁ (max c₂ c₃), ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS 𝓔 hE U δ e₁ S Λ e R' D o H1 H2 w478572 w836303 w678560 w009958 w116260 w003379 w063826 w399778 w047685 w376405
    w853896 w387398 w590728 w472450 w224212 w215338 w913925
  have hx : 0 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by omega) (hS.w069231.trans hS.w370779.w804391)
    have h3 : ((1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 h2
    norm_num at h3
    linarith
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.w350050.1
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) hS.w370779.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.w076532
  have hpre : (0 : ℝ) ≤ (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 := by positivity
  have w650544 : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c' ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    fun c' hc' => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w646872 hc') hpre) H1
  have w131836 : ∀ c' : ℕ, ∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) →
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c' ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q →
      Real.log Q ≤ U →
      ∀ J : ∀ α : w536022 κ m, w.w514595 sc Q ((w891380 η m α.2).w321324 h η),
        Le (w870006 𝓔 N Q) (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w204465 (w := w) 𝓔 N (w964453 h) R)
          (δ * Real.sqrt (Fintype.card (w536022 κ m))) := by
    intro c' Q _ hk _ hlo w974735 J
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    refine w472450 Q hk (le_trans H1 ?_) hlo w974735 J
    rw [← Real.exp_log hQ]
    exact Real.exp_le_exp.2 hlo
  have hS₁ := hS.mono hx (C' := C₁) (c' := c₁) (le_max_left _ _) (le_max_left _ _)
  have hS₂ := hS.mono hx (C' := C₂) (c' := c₂) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have w716014 := hS.mono hx (C' := C₃) (c' := c₃) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have A := h₁ B x w sc h η ε Θ m κ kl w202795 N R hS₁ 𝓔 hE U δ e₁ S Λ e R' D o
    (w650544 c₁ (le_max_left _ _)) H2 w478572 w836303 w678560 w009958 w116260 w003379 w063826 w399778 w047685 w376405 w853896 w387398 w590728 (w131836 c₁) w224212 w215338 w913925
  have w938593 := h₂ B x w sc h η ε Θ m κ kl w202795 N R hS₂ 𝓔 hE U δ e₁ S Λ e R' D o
    (w650544 c₂ ((le_max_left _ _).trans (le_max_right _ _))) H2 w478572 w836303 w678560 w009958 w116260 w003379 w063826 w399778 w047685 w376405 w853896 w387398 w590728
    (w131836 c₂) w224212 w215338 w913925
  have w202300 := h₃ B x w sc h η ε Θ m κ kl w202795 N R w716014 𝓔 hE U δ e₁ S Λ e R' D o
    (w650544 c₃ ((le_max_right _ _).trans (le_max_right _ _))) H2 w478572 w836303 w678560 w009958 w116260 w003379 w063826 w399778 w047685 w376405 w853896 w387398 w590728
    (w131836 c₃) w224212 w215338 w913925
  refine ⟨?_, w938593, w202300.1, ?_⟩
  · intro Q _ hQ w463900 J
    refine w879698 (A Q hQ w463900 J) ?_
    have hC : ((C₁ : ℕ) : ℝ) ≤ ((max C₁ (max C₂ C₃) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hC w376405
    gcongr
  · refine w975957 w202300.2 ?_ ?_ le_rfl
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end w920300.Base
