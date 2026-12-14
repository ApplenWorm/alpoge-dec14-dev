import Mathlib

set_option autoImplicit false
namespace w399838.w276988.w816299
open Filter Topology Matrix

theorem v899362 {G Y : Type} [Group G] [TopologicalSpace Y] {X : Set Y} (c : IsPreconnected X) {w583508 : G → Y → Prop} {y₀ : Y}
    (m : ∀ P y, w583508 P y → y ∈ X) (o : ∀ y ∈ X, ∃ P, ∀ᶠ y' in 𝓝[X] y, w583508 P y') (e : w583508 1 y₀) {Γ : Subgroup G}
    (q : ∀ γ ∈ Γ, ∀ y, ∃ y', ∀ P, w583508 P y → w583508 (γ * P) y') {b : ℕ} (f : G → Fin b)
    (s : ∀ P P' y y', w583508 P y → w583508 P' y' → f P = f P' → P' * P⁻¹ ∈ Γ) {Z : ℕ → G → Prop} (z0 : ∀ k, Z k 1)
    (z : ∀ k Q P P' y, Z k Q → w583508 P y → w583508 P' y → Z (k + 1) (Q * (P⁻¹ * P'))) :
    (∀ P y, w583508 P y → ∃ γ ∈ Γ, Z b (γ⁻¹ * P)) ∧ Γ ≤ Subgroup.closure {γ ∈ Γ | ∃ Q Q', Z (b + 1) Q ∧ Z b Q' ∧ γ = Q * Q'⁻¹} := by
  have ind : ∀ p : G → Prop, p 1 → (∀ P P' y, w583508 P y → w583508 P' y → p P → p P') → ∀ P y, w583508 P y → p P := fun p p1 p2 P y r =>
    c.induction₂' (fun x y => (∀ P, w583508 P x → p P) → ∀ P, w583508 P y → p P) (fun x a =>
      let ⟨Q, u⟩ := o x a
      u.mono fun y v => ⟨fun w P t => p2 _ _ _ v t (w Q (u.self_of_nhdsWithin a)),
        fun w P t => p2 _ _ _ (u.self_of_nhdsWithin a) t (w Q v)⟩) (fun _ _ _ _ _ _ u v w => v (u w)) (m _ _ e) (m _ _ r)
      (fun P t => p2 _ _ _ e t p1) P r
  have w944199 : ∀ γ ∈ Γ, ∃ y, w583508 γ y := fun γ a => (q γ a y₀).imp fun _ u => mul_one γ ▸ u 1 e
  let B : ℕ → Set G := fun k => k.rec Γ fun _ S => {P' | ∃ P ∈ S, ∃ y, w583508 P y ∧ w583508 P' y}
  have w747348 : ∀ k, ∀ P ∈ B k, (∃ y, w583508 P y) ∧ (∀ γ ∈ Γ, γ * P ∈ B k) ∧ ∃ γ ∈ Γ, Z k (γ⁻¹ * P) := fun k => by
    induction k with
    | zero => exact fun P a => ⟨w944199 P a, fun γ u => Γ.mul_mem u a, P, a, (inv_mul_cancel P).symm ▸ z0 0⟩
    | succ k ih =>
      rintro P' ⟨P, a, y, u, v⟩
      obtain ⟨-, i, γ, g, w⟩ := ih P a
      exact ⟨⟨y, v⟩, fun γ g => let ⟨y', t⟩ := q γ g y; ⟨_, i γ g, y', t _ u, t _ v⟩, γ, g, by
        simpa only [mul_assoc, mul_inv_cancel_left] using z k _ P P' y w u v⟩
  have w583709 : ∀ k, B k ⊆ B (k + 1) := fun k P a => let ⟨y, u⟩ := (w747348 k P a).1; ⟨P, a, y, u, u⟩
  have w462446 : ∀ k, ¬ B (k + 1) ⊆ B k → (f '' B k).ncard < (f '' B (k + 1)).ncard := fun k n =>
    Set.ncard_lt_ncard ⟨Set.image_mono (w583709 k), fun u => n fun P' a => by
      obtain ⟨P, v, w⟩ := u ⟨P', a, rfl⟩
      obtain ⟨⟨y, r⟩, i, -⟩ := w747348 k P v
      obtain ⟨y', r'⟩ := (w747348 (k + 1) P' a).1
      simpa using i _ (s P P' y y' r r' w)⟩
  have w810668 : ∀ k, ¬ B (k + 1) ⊆ B k → k < (f '' B (k + 1)).ncard := fun k => by
    induction k with
    | zero => exact fun n => (Nat.zero_le _).trans_lt (w462446 0 n)
    | succ k ih => exact fun n => (Nat.succ_le_of_lt (ih fun u => n fun _ ⟨P, a, v⟩ => ⟨P, u a, v⟩)).trans_lt (w462446 (k + 1) n)
  have w623347 : B (b + 1) ⊆ B b := by_contra fun n => (w810668 b n).not_ge ((Set.ncard_le_card _).trans_eq (by simp))
  have r : ∀ P y, w583508 P y → ∃ γ ∈ Γ, Z b (γ⁻¹ * P) := fun P y u => (w747348 b P (ind (· ∈ B b)
    (monotone_nat_of_le_succ w583709 b.zero_le Γ.one_mem) (fun P P' y u v a => w623347 ⟨P, a, y, u, v⟩) P y u)).2.2
  refine ⟨r, fun γ g => ?_⟩
  generalize hH : Subgroup.closure (_ : Set G) = H
  have st : ∀ P P' y, w583508 P y → w583508 P' y → (∃ γ ∈ Γ, γ ∈ H ∧ Z b (γ⁻¹ * P)) → ∀ γ' ∈ Γ, Z b (γ'⁻¹ * P') → γ' ∈ H :=
    fun P P' y u v ⟨γ, g, h, w⟩ γ' g' w' => mul_inv_cancel_left γ γ' ▸ H.mul_mem h (hH ▸ Subgroup.subset_closure
      ⟨Γ.mul_mem (Γ.inv_mem g) g', _, _, z b _ P P' y w u v, w', by group⟩)
  obtain ⟨y, u⟩ := w944199 γ g
  exact st γ γ y u u (ind (fun P => ∃ γ ∈ Γ, γ ∈ H ∧ Z b (γ⁻¹ * P)) ⟨1, Γ.one_mem, H.one_mem, by simpa using z0 b⟩
    (fun P P' y u v a => let ⟨γ', g', w⟩ := r P' y v; ⟨γ', g', st P P' y u v a γ' g' w, w⟩) γ y u) γ g
    ((inv_mul_cancel γ).symm ▸ z0 b)

variable {κ : Type} [Fintype κ] {c c' : ℝ} {χ : κ → ℝ}
theorem w305471 {Y : Type} {l : Filter Y} {Q : Y → Matrix κ κ ℝ} {Q₀ : Matrix κ κ ℝ} (t : ∀ i j, Tendsto (Q · i j) l (𝓝 (Q₀ i j)))
    (c0 : 0 < c') (h : 2 * c' ≤ c) (p : ∀ i, 0 < χ i) (a : ∀ i j, c * |Q₀ i j| ≤ χ i)
    (b : ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q₀ *ᵥ m) :
    ∀ᶠ y in l, (∀ i j, c' * |Q y i j| ≤ χ i) ∧ ∀ m : κ → ℝ, c' * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q y *ᵥ m := by
  refine (eventually_all.2 fun i => eventually_all.2 fun j => ((t i j).abs.const_mul c').eventually_le_const
    (by nlinarith [a i j, p i, abs_nonneg (Q₀ i j)])).and ((eventually_all.2 fun i =>
      (tendsto_finset_sum Finset.univ fun j _ => ((t i j).sub_const (Q₀ i j)).abs.add ((t j i).sub_const (Q₀ j i)).abs).eventually_le_const
        (show _ < 2 * c' * χ i by simpa using mul_pos (mul_pos two_pos c0) (p i))).mono fun y u m => ?_)
  have d : ∑ i, ∑ j, m i * (Q₀ i j * m j) ≤ ∑ i, ∑ j, (m i * (Q y i j * m j) +
      (|Q y i j - Q₀ i j| * m i ^ 2 + |Q y i j - Q₀ i j| * m j ^ 2) / 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self (Q y i j - Q₀ i j))) (sq_nonneg (m i - m j)),
        mul_nonneg (sub_nonneg.2 (neg_le_abs (Q y i j - Q₀ i j))) (sq_nonneg (m i + m j))]
  have e := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_right (u i) (sq_nonneg (m i))
  have g := mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (p i).le (sq_nonneg (m i)))
  have b := b m
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at d
  rw [Finset.sum_comm (f := fun i j => |Q y i j - Q₀ i j| * m j ^ 2)] at d
  simp only [Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_assoc, ← Finset.mul_sum] at e
  simp only [dotProduct, mulVec, Finset.mul_sum _ _ (m _)] at b ⊢
  linarith
theorem w536605 {A B : Matrix κ κ ℤ} {a b n : ℕ} (h : Fintype.card κ * (a * b) ≤ n) (u : ∀ i j, |A i j| ≤ a) (v : ∀ i j, |B i j| ≤ b) (i j) :
    |(A * B) i j| ≤ n :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (u i l) (v l j) (abs_nonneg _) a.cast_nonneg)).trans (by rw [nsmul_eq_mul]; exact_mod_cast h))

end w399838.w276988.w816299
