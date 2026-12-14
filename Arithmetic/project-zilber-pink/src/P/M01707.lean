module
public import P.M28495
public import P.M86901

@[expose] public section

noncomputable section

namespace w439130.w611278.v281166

variable {g M : ℕ}

theorem w791003 {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : w439002 level slope)
    (hM : 0 < M) (hdvd : w109464 level g ∣ M) : w031002 g M (w442725 slope g M) := by
  obtain ⟨hpos, h4, w307406⟩ := h g
  obtain ⟨w842435, -, w901158⟩ := h (g + 1)
  have w944241 : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have w143430 : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have w573381 : w764859 g M (max 1 (slope g M)) := (w307406 M hM w944241).mono (le_max_right _ _)
  have hv' : w764859 (g + 1) M (max 1 (slope (g + 1) M)) :=
    (w901158 M hM w143430).mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have w860464 : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have w438011 : 4 ∣ M := h4.trans w944241
  unfold w442725
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (w750427 hM w573381 h1 a).mono (by omega)
  · have w513829 := w041875 hM w573381 h1 f
    exact w513829.mono (by omega)
  · exact (w287283 hM w573381 h1 E).mono (by omega)
  · exact (w573983 hM w438011 (fun a => w750427 hM hv' w860464 a) f c).mono (by omega)

theorem w087200 {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : w439002 level slope) :
    w475963 (w109464 level) (w575119 slope) := by
  intro g
  refine ⟨Nat.mul_pos (h g).1 (h (g + 1)).1, fun M hM hdvd => ?_⟩
  have hle : w442725 slope g M ≤ w575119 slope (g + M) := by
    unfold w575119
    calc w442725 slope g M ≤ ∑ M' ∈ Finset.range (g + M + 1), w442725 slope g M' :=
          Finset.single_le_sum (f := fun M' => w442725 slope g M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ g' ∈ Finset.range (g + M + 2), ∑ M' ∈ Finset.range (g + M + 1), w442725 slope g' M' :=
          Finset.single_le_sum (f := fun g' => ∑ M' ∈ Finset.range (g + M + 1), w442725 slope g' M')
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨c1, c2, w915672, w905775⟩ := w791003 h hM hdvd
  exact ⟨fun a => (c1 a).mono hle, fun f => (c2 f).mono hle, fun E => (w915672 E).mono hle,
    fun f c => (w905775 f c).mono hle⟩

end w439130.w611278.v281166
