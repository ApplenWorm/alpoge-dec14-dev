import P.M42459
set_option autoImplicit false

namespace w249175.P.w391703
open w242173.K
open Matrix hiding vec
theorem w905775 (x : Fin 4) : ∃ (y : Fin 4) (z : ℤ), -(((x : ℕ) : ℝ) / (4 : ℕ)) = ((y : ℕ) : ℝ) / (4 : ℕ) + z := by
  fin_cases x
  exacts [⟨0, 0, by norm_num⟩, ⟨3, -1, by norm_num⟩, ⟨2, -1, by norm_num⟩, ⟨1, -1, by norm_num⟩]
theorem v480196 {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : w421579 W) (b : w529675 (Fin h) 4) :
    ∃ (b' : w529675 (Fin h) 4) (t : ℚ), ∀ a, v821038 4 W (-a) b = ex t * v821038 4 W a b' := by
  choose y z c using w905775
  let b' : w529675 (Fin h) 4 := (y ∘ b.1, y ∘ b.2)
  let l : (Fin h → ℤ) × (Fin h → ℤ) := (z ∘ b.1, z ∘ b.2)
  have q : -v749107 b = v749107 b' + w502884 l := Prod.ext (funext fun i => c _) (funext fun i => c _)
  obtain ⟨t, ht⟩ : ∃ t : ℚ, sym (w502884 l) (v749107 b') = t :=
    ⟨(fun i => (l.1 i : ℚ)) ⬝ᵥ (w123946.w837989 b').2 - (fun i => (l.2 i : ℚ)) ⬝ᵥ (w123946.w837989 b').1, by simp [sym, w502884, v749107, w123946.w837989, dotProduct]⟩
  refine ⟨b', (l.1 ⬝ᵥ l.2 : ℤ) - t, fun a => ?_⟩
  have k := congrFun (w883849 1 (v749107 b') (w502884 l) (w242173.K.w385834 W)) (((4 : ℕ) : ℝ) • a)
  rw [s.w518426, ← q, ht] at k
  have e1 : v821038 4 W (-a) b = v159054 1 (-v749107 b) (w242173.K.w385834 W) (((4 : ℕ) : ℝ) • a) := by
    have : sym (v749107 b) (-(((4 : ℕ) : ℝ) • a)) = sym (-v749107 b) (((4 : ℕ) : ℝ) • a) := by simp [sym]
    unfold v821038 v159054
    rw [smul_neg, this, ← w932225, neg_add, neg_neg]
  refine mul_left_cancel₀ (w384488 ((1 : ℝ) * ((t : ℝ) : ℂ))) ?_
  rw [e1, ← mul_assoc, ← w340837, show ((1 : ℝ) * ((t : ℝ) : ℂ) + (((l.1 ⬝ᵥ l.2 : ℤ) - t : ℚ) : ℂ)) = ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) by
    rw [Rat.cast_sub, Rat.cast_intCast, Complex.ofReal_ratCast, Complex.ofReal_one]; ring, w204903]
  refine k.symm.trans ?_
  simp only [v821038, v159054, Pi.smul_apply, smul_eq_mul]
  ring
theorem v537254 : w335149 fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, w478944 (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a := by
  intro h e W c ε θ w457948 T _ x τ ρ P
  choose σ t ht using w391703.v480196 w457948.sg
  let J : Matrix (w529675 (Fin h) 4) (w529675 (Fin h) 4) Q := of fun b j => if j = σ b then ε (t b) else 0
  have w513829 : ∀ y b, (J *ᵥ y) b = ε (t b) * y (σ b) := fun y b => by simp [J, mulVec, dotProduct]
  have ne : ∀ {v} {s : ℂ} {y}, v821038 4 W v = s • y → s ≠ 0 := fun {v s y} k z =>
    w457948.sg.w937067 (m := 4) (by decide) (by norm_num) v (by rw [k, z, zero_smul])
  have key : ∀ a v (s : ℂ), v821038 4 W v = s • (e ∘ x a) → ∀ b, v821038 4 W (-v) b = s * e ((J *ᵥ x a) b) := fun a v s k b => by
    rw [ht, k, w513829, map_mul, w457948.ex]
    simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  refine ⟨J, fun a => ?_, fun a a2 => ?_⟩ <;> obtain ⟨v, w573381⟩ := QuotientAddGroup.mk_surjective (ρ a) <;>
    obtain ⟨s, k⟩ := P.val a v w573381.symm
  · obtain ⟨s', k'⟩ := P.val (-a) (-v) (by rw [map_neg, ← w573381]; rfl)
    have w : ∀ b, s' * e (x (-a) b) = s * e ((J *ᵥ x a) b) := fun b => (congrFun k' b).symm.trans (key a v s k b)
    obtain ⟨b, w277002⟩ := Function.ne_iff.1 (w457948.sg.w937067 (m := 4) (by decide) (by norm_num) (-v))
    have w747348 : s' * e (x (-a) b) ≠ 0 := fun z => w277002 ((congrFun k' b).trans z)
    have w583709 : (J *ᵥ x a) b ≠ 0 := fun z => w747348 (by rw [w, z, map_zero, mul_zero])
    refine ⟨x (-a) b / (J *ᵥ x a) b, div_ne_zero (fun z => w747348 (by rw [z, map_zero, mul_zero])) w583709, funext fun i => e.injective
      (mul_left_cancel₀ (ne k') ?_)⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, ← mul_assoc, ← mul_div_assoc, w, w, mul_div_cancel_right₀ _ ((map_ne_zero e).2 w583709)]
  · have m : v + v ∈ w239205.T.w433119 h := (QuotientAddGroup.eq_zero_iff _).1 (by
      rw [QuotientAddGroup.mk_add, w573381, ← map_add, ← two_nsmul, a2, map_zero])
    obtain ⟨l, hl⟩ : ∃ l, w502884 l = v + v := AddSubgroup.closure_induction (fun _ m => m) ⟨0, by ext <;> simp [w502884]⟩
      (by rintro _ _ - - ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l + l', by ext <;> simp [w502884]⟩)
      (by rintro _ - ⟨l, rfl⟩; exact ⟨-l, by ext <;> simp [w502884]⟩) m
    have w := w457948.sg.w520184 (m := 4) (by decide) (-v) l
    have z : sym (-v) (v + v) = 0 := by simp [sym, dotProduct_comm v.1 v.2]
    rw [hl, neg_add_cancel_left, z, Complex.ofReal_zero, mul_zero, w340790, one_smul] at w
    exact funext fun b => e.injective (mul_left_cancel₀ (ne k) ((key a v s k b).symm.trans (congrFun (w.symm.trans k) b)))
end w249175.P.w391703
