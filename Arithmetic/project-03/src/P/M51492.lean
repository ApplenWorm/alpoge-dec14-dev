module
public import P.M35967
public import P.M62836
public import P.M92482

@[expose] public section

noncomputable section

namespace w439130.w611278

def w045875 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, w669896 g' M c) ∧ w396858 g c M ∧ w396858 g c (M / 2)

theorem w045875.w219980 {g M : ℕ} {c : ℝ} (h : w045875 g c M) : 0 < c := h.1

theorem w045875.v585129 {g M : ℕ} {c : ℝ} (h : w045875 g c M) : 0 < M := h.2.1

theorem w045875.w047387 {g M : ℕ} {c : ℝ} (h : w045875 g c M) : 4 ∣ M := h.2.2.1

theorem w045875.w592122 {g M : ℕ} {c : ℝ} (h : w045875 g c M) {g' : ℕ} (hg : g' ≤ g) :
    w669896 g' M c := h.2.2.2.1 g' hg

theorem w045875.w054646 {g M : ℕ} {c : ℝ} (h : w045875 g c M) : w396858 g c M := h.2.2.2.2.1

theorem w045875.w224217 {g M : ℕ} {c : ℝ} (h : w045875 g c M) : w396858 g c (M / 2) :=
  h.2.2.2.2.2

theorem w669896.v034485 {g M : ℕ} {c c' : ℝ} (h : w669896 g M c) (hc : c' ≤ c) : w669896 g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => w149763.v034485 hc hΓ

theorem w045875.mono {g g' M : ℕ} {c : ℝ} (h : w045875 g c M) (hg : g' ≤ g) : w045875 g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, w158765⟩ := h
  exact ⟨hc, hM, h4, fun g'' w988809 => hr g'' (w988809.trans hg), ha.mono hg le_rfl, w158765.mono hg le_rfl⟩

theorem w355859 {g D M : ℕ} (hD : 0 < D) (hM : w019719 g D ≤ M) : w396858 g (1 / D) M := by
  intro g' hg'
  have w462571 : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : w019719 g' D ≤ M := le_trans (by unfold w019719; gcongr; exact w361145 hg') hM
  have he : 0 < w586235 g' := lt_of_lt_of_le (by norm_num) (w899859 g')
  refine ⟨w339028 (g := g') hD he hle, w468601 (g := g') hD (le_trans ?_ hle)⟩
  unfold w019719
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * w586235 g' :=
    Nat.le_mul_of_pos_right _ he
  omega

theorem w624611 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → w396858 g c M := by
  have hD : 0 < ⌈1 / c⌉₊ + 1 := Nat.succ_pos _
  have hlt : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have w058356 : 1 / ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ c := ((one_div_lt hc (by positivity)).mp hlt).le
  exact ⟨w019719 g (⌈1 / c⌉₊ + 1), fun M hM => (w355859 hD hM).mono le_rfl w058356⟩

theorem w254651 (h : w005582) (g : ℕ) :
    ∃ (c : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → w045875 g c M := by
  choose c hc w418967 using h
  have w713276 : (Finset.range (g + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos g)⟩
  have hpos : 0 < (Finset.range (g + 1)).inf' w713276 c :=
    (Finset.lt_inf'_iff w713276).mpr fun b _ => hc b
  have hle : ∀ g' ≤ g, (Finset.range (g + 1)).inf' w713276 c ≤ c g' := fun g' hg' =>
    Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hg'))
  obtain ⟨M₀, w140021⟩ := w624611 g hpos
  exact ⟨_, 2 * M₀, fun M hM w646646 h4 =>
    ⟨hpos, w646646, h4, fun g' hg' => (w418967 g' M w646646 h4).v034485 (hle g' hg'), w140021 M (by omega),
      w140021 (M / 2) (by omega)⟩⟩

end w439130.w611278
