import P.M57218
import P.M36293
import P.M37916
import P.M93362
import P.M86467
import P.M74950
import P.M98665
import P.M11575
import P.M09790

namespace w439130.w402975

open V.w618655 w705092 w705092.w374723

structure w032377 (G : ℕ → ℕ) : Prop where
  good : w767388 G
  w727006 : v074912.v602443 G
  w691511 : v518328.v633830 G (w126701 G)
  w342749 : w855058 G w156824

theorem w446546 {G₀ G K : ℕ → ℕ} (h₀ : w767388 G) (hK : w767388 K) (le : ∀ b, w126701^[9] G b ≤ K b) (w797214 : ∀ b, G₀ b ≤ K b)
    (v : w534333.w386600 G₀) : w032377 (w126701 K) := by
  have t := w818269 (h₀.w812168 3) fun _ h => w673938 _ _ ⟨h₀, h⟩
  have nine : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[9] G = f (f (f (f (f (f (f^[3] G)))))) := fun _ => rfl
  rw [nine] at le
  generalize w126701 (w126701^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.w126701.w126701.w126701.w126701
  have down : ∀ {A P}, (∀ b, A b ≤ K b) → w855058 A^[99 ^ 0] P → w855058 K^[99 ^ 0] P :=
    fun l h _ h' => h _ fun b => (l b).trans (h' b)
  have small := down le ((Cone.w034197 t w374723.w652370 Cone.w652370).next h₈)
  have w727006 := down le (((((t.w727006.next h₄).next h₄.w126701).next h₄.w126701.w126701).next h₄.w126701.w126701.w126701).next h₈)
  have w233073 := hK.w858901 0 fun _ h => w893962 w797214 h (w727006.at hK 0) v
  have w942729 := hK.w858901 0 fun _ h => v518328.w256781 _ _ h (w727006.at hK 0) (small.at hK 0)
  have w574703 := (hK.w858901 1 fun _ h => w959247 h (w233073.at hK 1) (w942729.at hK 1)).next hK
  have h₉ := hK.w126701
  have w870656 := (w727006.next hK).at h₉ 0
  exact ⟨h₉, w870656, v518328.w315120 _ _ (w533254 t.lift t.etale t.dual t.ext _ h₉ w870656), w574703⟩

theorem w251724 {f : ℕ → ℕ} (hf : Monotone f) (h : ∀ x, 2 ^ (x + 2) ≤ f x) : w767388 f^[5] := by
  refine ⟨hf.iterate 5, fun b => ?_⟩
  have up : ∀ {x y}, x ≤ y → 2 ^ x ≤ f y := fun l => (Nat.pow_le_pow_right two_pos (by omega)).trans (h _)
  have lt : b + 2 ≤ 2 ^ (b + 2) := Nat.lt_two_pow_self.le
  have h₂ : (b + 2) * (b + 2) ≤ f (f b) := by
    refine le_trans ?_ (up ((Nat.mul_le_pow (by norm_num) (b + 2)).trans (h b)))
    rw [two_mul, pow_add 2 (b + 2)]
    exact Nat.mul_le_mul lt lt
  have h₃ : (b + 2) ^ (b + 2) ≤ f (f (f b)) := by
    refine le_trans ?_ (up h₂)
    rw [pow_mul]
    exact Nat.pow_le_pow_left lt _
  exact h₃.trans ((Nat.lt_two_pow_self.le.trans (up le_rfl)).trans (Nat.lt_two_pow_self.le.trans (up le_rfl)))

theorem w660315 {m : ℕ} (hm : 3 ≤ m) : w767388 (ack m)^[5] := w251724 (ack_mono_right m) fun x => by
  have := w717458 hm x
  have := Nat.two_pow_pos x
  rw [pow_add]
  omega

theorem w941856 (b : ℕ) : w534333.w958404 b ≤ (ack 16)^[5] b := by
  have w803773 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  rw [w534333.w958404, three]
  refine w258389 (m := 15) (by norm_num) (w258389 (m := 14) (by norm_num) (w258389 (m := 13) (by norm_num)
    (w803773 _ (ack_mono_right 13) fun x => ?_))) b
  have := add_add_one_le_ack 13 x
  omega

theorem w339324 : ∃ G, w032377 G ∧ (∀ b, G b ≤ ack 18 (b + 5)) ∧ ∀ b, w126701 (w126701 G) b ≤ ack 20 (b + 5) := by
  have row : ∀ k b, (ack k)^[5] b ≤ ack (k + 1) (b + 5) := fun k b => Nat.add_comm 5 b ▸ w120644 k 5 b
  have key : ∀ m, 13 ≤ m → (∀ b, w534333.w958404 b ≤ (ack m)^[5] b) → ∃ G, w032377 G ∧
      (∀ b, G b ≤ ack (m + 2) (b + 5)) ∧ ∀ b, w126701 (w126701 G) b ≤ ack (m + 4) (b + 5) := fun m hm w797214 => by
    have le : ∀ b, w126701^[9] (ack 4)^[5] b ≤ (ack m)^[5] b := fun b => (w069405 (fun _ => le_rfl) 9 b).trans
      ((ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x hm) 5 b)
    have h := w446546 (w660315 (by norm_num)) (w660315 (m := m) (by omega)) le w797214 w110700.1.2.1
    have j₁ := w258389 (m := m) (by omega) fun _ => le_rfl
    generalize w126701 (ack m)^[5] = K at h j₁
    exact ⟨K, h, fun b => (j₁ b).trans (row _ b),
      fun b => (w258389 (by omega) (w258389 (by omega) j₁) b).trans (row _ b)⟩
  exact key 16 (by norm_num) w941856

theorem w032377.w122231 {G : ℕ → ℕ} (k : w032377 G) : w855058 (w126701 G)^[99 ^ 1] w858033 :=
  k.good.w126701.w858901 0 fun _ h => w927869 w634746 k.good h k.w727006 k.w691511 (k.w342749 _ fun _ => le_rfl)

theorem v940478 : w451509 :=
  have ⟨_, k, a, b⟩ := w339324
  ⟨k.w342749 _ a, k.w122231.next k.good.w126701 (by norm_num) _ b⟩

theorem v768555 : ∃ G, Lift G (fun g => ack 20 (g + 5)) ∧ w858033 G :=
  have ⟨_, k, _, b⟩ := w339324
  ⟨_, k.good.w126701.w059522 1 fun g => (k.good.w126701.w111181 (by norm_num) g).trans (b g),
    k.w122231 _ fun _ => le_rfl⟩

end w439130.w402975
