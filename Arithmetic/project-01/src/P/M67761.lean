import P.M70493
import P.M07811

namespace w595962

private theorem w906023 : v298554 id 4 w519040 :=
  have h : v298554 id 0 fun g : ℕ => g := .v929462 .id fun _ => le_rfl
  have h₁ := h.add (.const (c := 1) (by decide))
  .mul (h₁.mono (by decide)) (.pow (h₁.mul (.const (by decide))) (h.mono (by decide)))

private theorem w565870 :
    v298554 (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) 1 fun x => w184670 x.1 x.2.1 x.2.2 :=
  .mul (.v929462 (w823596.w686899.v206528 .snd) fun _ => by omega) (.v929462 (w823596.w686899.snd .snd) fun _ => by omega)

theorem w866614 : Computable w519040 ∧ (Computable fun x : ℕ × ℕ × ℕ => w184670 x.1 x.2.1 x.2.2) ∧
    Computable w543411 ∧ Computable₂ w965672 :=
  ⟨w906023.1, w565870.1, w173613.1, w452425.1⟩

theorem w090769 {r : ℕ} (hr : 5 ≤ r) : (∀ g, w519040 g ≤ ack r (g + 5)) ∧
    (∀ g N k, w184670 g N k ≤ ack r (g + N + k + 5)) ∧ (∀ g, w543411 g ≤ ack r (g + 5)) ∧
    ∀ g M, w965672 g M ≤ ack r (g + M + 5) :=
  ⟨fun g => (w906023.w704225 (by decide) g).trans (ack_mono_left _ hr),
    fun g N k => (w565870.w704225 (by decide) (g, N, k)).trans (ack_mono_left _ hr),
    fun g => (w173613.w704225 (by decide) g).trans (ack_mono_left _ hr),
    fun g M => (w452425.w704225 (by decide) (g, M)).trans (ack_mono_left _ hr)⟩

end w595962
