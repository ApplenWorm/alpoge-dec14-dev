import P.M28939

set_option autoImplicit false

namespace w056784.v080436
open w299695

variable {k k' g g' M M' : ℕ}

theorem w641148 (g : ℕ) : w524132 (g + 65536) := Nat.le_add_left _ _

theorem v558824 (h : v080436 k g M) (l : E k' (g' + 65536) ≤ E k (g + 65536)) : v080436 k' g' M :=
  ⟨h.1, (Nat.factorial_dvd_factorial l).trans h.2⟩

theorem mono (h : v080436 k g M) (hk : k' ≤ k) (hg : g' ≤ g) : v080436 k' g' M :=
  h.v558824 ((w689939 k' (Nat.add_le_add_right hg _)).trans (w848451 hk _))

theorem v375454 (h : v080436 k g M) (h0 : 0 < M') (d : M ∣ M') : v080436 k g M' := ⟨h0, h.2.trans d⟩

theorem v177035 (h : v080436 k g M) {a : ℕ} (h0 : 0 < a) (l : a ≤ E k (g + 65536)) : a ∣ M :=
  (Nat.dvd_factorial h0 l).trans h.2

theorem le (h : v080436 k g M) : E k (g + 65536) ≤ M := (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)

theorem w744622 (h : v080436 k g M) : w524132 M := ((w641148 g).E k).mono h.le

theorem w131021 (h : v080436 k g M) : g ≤ M := (w718892 k (Nat.le_add_right _ _)).trans h.le

theorem v791119 (h : v080436 (k + 1) g M) (l : Le 98 (g + 65536) g') : v080436 k g' M :=
  h.v558824 (w579519 k 1 _ ▸ w689939 k (w938564 (w641148 g) (Le.add l Le.v952775)))

theorem v863677 (h : v080436 (k + 1) g M) : v080436 k (g + g) M :=
  h.v791119 (Le.add (Le.v570375 (Nat.le_add_right _ _)) (Le.v570375 (Nat.le_add_right _ _)))

theorem v639272 (h : v080436 (k + 1) g M) : v080436 k (g + 1) M := h.v791119 (Le.add (Le.v570375 (Nat.le_add_right _ _)) Le.v952775)

theorem w499190 {P : ℕ → Prop} (h : ∀ M, v080436 k g M → P M) : w810138.w143928 P :=
  ⟨_, Nat.factorial_pos _, fun M h0 d => h M ⟨h0, d⟩⟩

end w056784.v080436
