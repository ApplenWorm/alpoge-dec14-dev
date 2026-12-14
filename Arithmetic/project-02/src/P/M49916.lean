import P.M35364
import P.M82969

noncomputable section
namespace w439130.w285463
open Module NumberField

def w140487 : w769627 := fun _ _ _ P => sInf {h | P.w850296 h}

def w328296 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → w467316 γ n w140487

def w885285 (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.w236986 + P.v838020 → P.C.w236986 + P.v838020 ≤ s →
    w140487 F P ≤ (1 + 1 / (s + 1)) * P.v579723 + G s

theorem w619867 (w551448 : w871506) (w739387 : w376205) : w328296 := by
  intro γ n hn hyp Φ
  obtain ⟨c, hc⟩ := w551448 γ (n - 1) (by omega) Φ.tow945100 _ _ _ _ _ Φ.w649625 Φ.pos Φ.presentation
  obtain ⟨c', hc'⟩ := w739387 γ (n - 1) (by omega) Φ.tow945100 _ _ _ _ _ Φ.w649625 Φ.pos Φ.presentation
  refine ⟨max c c', fun F _ _ P w gen hw => ?_⟩
  have low : w - c ∈ lowerBounds {h | P.w850296 h} := fun h hh => sub_le_iff_le_add.2 (hc F P w gen hw h hh)
  have h₁ : w140487 F P ≤ w + c' := csInf_le ⟨_, low⟩ (hc' F P w gen hw)
  have h₂ : w - c ≤ w140487 F P := le_csInf ⟨_, hc' F P w gen hw⟩ low
  exact abs_le.2 ⟨by linarith [le_max_left c c'], by linarith [le_max_right c c']⟩

theorem w484908 {G : ℕ → ℕ} (all : v875870) (w551448 : w871506) (w739387 : w245319 G) :
    w885285 G := by
  intro s F _ _ P deg hyp le
  obtain ⟨N, Φ, hΦ⟩ := all _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := w551448 _ _ hyp (Φ i).tow945100 _ _ _ _ _ (Φ i).w649625 (Φ i).pos (Φ i).presentation
  exact csInf_le ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩ (w739387 s F P deg le)

end w439130.w285463
