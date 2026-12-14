module
public import P.M35354
public import P.M34237
public import P.M80273
public import P.M32868
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w622979 {M d : ℕ} (hM : 0 < M) {G : w034115 g}
    (hG : G ∈ w104117 g M d) : w395818 ⊤ M G ∧ w912376 d G := by
  induction hG using Submodule.span_induction with
  | mem F hF =>
    exact ⟨(w980476 hM (w666302 g M hF.1)).mono le_top, hF.2⟩
  | zero =>
    exact ⟨by simpa using w995490 (g := g) (L := ⊤) M (Subfield.zero_mem _),
      w583883 d⟩
  | add F G _ _ hF hG => exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  | smul a F _ hF => exact ⟨hF.1.smul (Subfield.mem_top a), hF.2.smul a⟩

private theorem w852848 {g M : ℕ} {c C : ℝ} (hL : w045875 g c M) (w819175 : 0 ≤ C)
    (hC₁ : ∀ (H : w034115 g) (B e : ℕ) (S : ℝ) (x₀ : w144373 g), w395818 ⊤ M H →
      (∀ d m, w474517 m < B → w852991 M d m H = 0) → x₀.1 none = 1 →
      w149763 c (w144437 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (w252331 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : w652857 (fun p => x₀.1 (some p)) s ∈ w144373 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (w252331 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1))
    (d : ℕ) (F : w034115 g) (hF : F ∈ w104117 g M d)
    (w307406 : ∀ (Γ : w398124 g M) (G : w034115 g), G ∈ w104117 g M d → Γ.v576004 G = F →
      ∀ m, (w474517 m : ℝ) ≤ C * (d + 1) → w852991 M d m G = 0) : F = 0 := by
  have hsup := w476117 hL
  have w646646 : 0 < M := hL.v585129
  by_contra hF0
  obtain ⟨Γ, G, x₀, S, hG, hΓ, hx1, hS, w736210, w800715, w974735⟩ := hsup d F hF hF0
  obtain ⟨w293279, w779249⟩ := w622979 w646646 hG
  have hx : 0 ≤ C * ((d : ℝ) + 1) := mul_nonneg w819175 (by positivity)
  have w639332 : ∀ d' m, w474517 m < ((⌊C * ((d : ℝ) + 1)⌋₊ + 1 : ℕ) : ℤ) →
      w852991 M d' m G = 0 := by
    intro d' m hm
    rcases eq_or_ne d' d with rfl | hd
    · refine w307406 Γ G hG hΓ m ?_
      have hle : w474517 m ≤ (⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) := by
        push_cast at hm
        omega
      calc (w474517 m : ℝ) ≤ ((⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) : ℝ) := by exact_mod_cast hle
        _ = (⌊C * ((d' : ℝ) + 1)⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ C * ((d' : ℝ) + 1) := Nat.floor_le hx
    · exact w199160 w646646 w293279 w779249 hd m
  have hB := hC₁ G _ d S x₀ w293279 w639332 hx1 hS w736210 w800715 fun s hs => w974735 _
  have hlt := Nat.lt_floor_add_one (C * ((d : ℝ) + 1))
  push_cast at hB
  linarith

theorem w464697 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) : ∃ C : ℝ,
    ∀ (d : ℕ) (F : w034115 g), F ∈ w104117 g M d →
      (∀ (Γ : w398124 g M) (G : w034115 g), G ∈ w104117 g M d → Γ.v576004 G = F →
        ∀ m, (w474517 m : ℝ) ≤ C * (d + 1) → w852991 M d m G = 0) → F = 0 := by
  obtain ⟨C₁, hC₁⟩ := w361679 hL.w219980 hL.v585129 hL.w054646
  refine ⟨max C₁ 0, w852848 hL (le_max_right _ _) fun H B e S x₀ hH hB hx₀ hS w713276 w800715 w974735 => ?_⟩
  exact (hC₁ H B e S x₀ hH hB hx₀ hS w713276 w800715 w974735).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem w249346 {g M : ℕ} (hL : w045875 g (1 / w600253 g) M) (d : ℕ) (F : w034115 g)
    (hF : F ∈ w104117 g M d)
    (h : ∀ (Γ : w398124 g M) (G : w034115 g), G ∈ w104117 g M d → Γ.v576004 G = F →
      ∀ m, w474517 m ≤ (w355307 g M : ℤ) * (d + 1) → w852991 M d m G = 0) : F = 0 :=
  w852848 hL (Nat.cast_nonneg _) (w442590 hL.v585129 hL.w054646) d F hF
    fun Γ G hG hΓ m hm => h Γ G hG hΓ m (by exact_mod_cast hm)

theorem w500877 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∃ C : ℝ,
    ∀ (d : ℕ) (F : w034115 g), F ∈ w104117 g M d →
      (∀ (Γ : w398124 g M) (G : w034115 g), G ∈ w104117 g M d → Γ.v576004 G = F →
        ∀ m, (w474517 m : ℝ) ≤ C * (d + 1) → w852991 M d m G = 0) → F = 0 := by
  obtain ⟨c, M₀, hL⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w464697 (hL M hM w646646 h4)⟩

end w439130.w611278
