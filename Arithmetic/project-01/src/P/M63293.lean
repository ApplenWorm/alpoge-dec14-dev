import P.M42459
import P.M12672
import P.M79215
import P.M13383
set_option autoImplicit false

namespace w249175.P
open w217432 w239205.T w242173.K
theorem w582676 (hk : w249175.w678707) (ql : w249175.v675595) (cmp : w249175.w720146) (w530000 : w249175.w020474) : w249175.w385617 := by
  intro g G _ e Λ u B I₁ I₂ I _ _ _ H₁ H₂ H y₁ y₂ y j k s₁ s₂ s h a
  obtain ⟨q₁, C₁, b₁⟩ := w530000 g G e Λ u B I₁ H₁ y₁ s₁
  obtain ⟨q, C₀, b⟩ := w530000 g G e Λ u B I H y s
  obtain ⟨w814040, t₁, n₁, v₁⟩ := s₁.ex
  obtain ⟨w161866, t₂, n₂, v₂⟩ := s₂.ex
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  have f₁ := (w635221.sym (w635221.w296653 H₁) t₁.diff n₁ t₁.w443008 v₁).v454453 j
  have f₂ := w635221.sym (w635221.w296653 H₂) t₂.diff n₂ t₂.w443008 v₂
  have α := f₁.w401430 f₂
  have β := (w635221.sym (w635221.w296653 H) t.diff n t.w443008 v).v454453 k
  rw [w635221.v957874 h] at α
  obtain ⟨m, Λ', F, le, T⟩ := B.w314679
  obtain ⟨⟨C, cp, hC⟩, -⟩ := w851393.w502884 B.w502884.2
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  obtain ⟨K, hK⟩ := cmp _ _ _ _ e _ _ F C α.diff β.diff (fun z => ⟨α.ne z, β.ne z⟩) ⟨isOpen_univ, isPreconnected_univ, w605986 isOpen_univ T.diff.differentiableOn,
    fun z _ => T.ne z, ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, pr z w h.2⟩⟩, fun z _ => T.w729444 z⟩ cp fun z => (hC z).imp fun w h => ⟨h.1, (pr z w h.2).elim fun c r => by
      have p := α.w443008 _ h.2 w
      have p' := β.w443008 _ h.2 w
      rw [add_sub_cancel] at p p'
      exact ⟨_, c, p, p', r⟩⟩
  have key : ∀ a, j * w626589 (ht ∘ y₁) a ≤ k * w626589 (ht ∘ y) a + (K + j * C₁ + k * C₀) / 2 := fun a => by
    obtain ⟨z, m⟩ := B.w069986 a
    obtain ⟨c, p⟩ := α.val z a m
    obtain ⟨c', p'⟩ := β.val z a m
    have w : |ht (w401430 (v454453 j (w401430 (y₁ a) (y₁ (-a)))) (w401430 (y₂ a) (y₂ (-a)))) - ht (v454453 k (w401430 (y a) (y (-a))))| ≤ K := hK z _ _ c c' p p'
    have m' : (-z, -a) ∈ u := neg_mem m
    rw [(hk _ _ (v454453 j (w401430 (y₁ a) (y₁ (-a)))) (w401430 (y₂ a) (y₂ (-a)))).2.2.2.1 ((f₁.val z a m).elim fun _ r => w635221.w059136 (f₁.ne z) r) ((f₂.val z a m).elim fun _ r => w635221.w059136 (f₂.ne z) r),
      (hk _ I (w401430 (y₁ a) (y₁ (-a))) 0).2.2.2.2.1, (hk _ I (w401430 (y a) (y (-a))) 0).2.2.2.2.1,
      (hk _ _ (y₁ a) (y₁ (-a))).2.2.2.1 ((v₁ z a m).elim fun _ r => w635221.w059136 (n₁ z) r) ((v₁ _ _ m').elim fun _ r => w635221.w059136 (n₁ _) r),
      (hk _ _ (y a) (y (-a))).2.2.2.1 ((v z a m).elim fun _ r => w635221.w059136 (n z) r) ((v _ _ m').elim fun _ r => w635221.w059136 (n _) r)] at w
    linarith [(abs_le.1 w).2, (hk _ I (w401430 (y₂ a) (y₂ (-a))) 0).1, mul_le_mul_of_nonneg_left (abs_le.1 (b₁ a)).1 j.cast_nonneg, mul_le_mul_of_nonneg_left (abs_le.1 (b a)).2 k.cast_nonneg]
  refine w635221.fin (K := (K + j * C₁ + k * C₀) / 2) fun n => ?_
  have w := key (n • a)
  rwa [(ql G _ q₁.2).1, (ql G _ q.2).1, mul_left_comm, mul_left_comm (k : ℝ)] at w
end w249175.P
