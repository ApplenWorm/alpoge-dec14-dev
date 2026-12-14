import P.M39962

set_option autoImplicit false
noncomputable section
namespace w581521.LT
open Matrix w581521.Lie LieAlgebra LieModule LieSubalgebra Finset
open w581521.E (w075903 w479701)

theorem w698839 (w939384 : w832049) (w457948 : v824674) : E.w512857 := by
  intro 𝔤 _ _ _ _ H r b 𝔰 _ _ _ _ H' r' b' f 𝓜 w085608 w279730 hM ⟨x₀, m₀, c₀⟩ w120220
  classical
  have w379032 := w711622 w085608
  replace w279730 : ∀ z ∈ H', f z ∈ H := fun z m => w279730 ⟨z, m, rfl⟩
  have := b.isLieAbelian_cartan
  have w085426 : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  obtain ⟨I, _, B, w, W⟩ := w117333 b
  obtain ⟨J, _, B', w', W'⟩ := w117333 b'
  choose z a using fun x : 𝓜 => w732004 (b' := b') w379032 (hM _ x.2).2.2 fun z m => w085426 _ (hM _ x.2).1 _ (w279730 z m)
  choose q w087246 w105579 using fun x => (a x).min (b' := b') w379032 (hM _ x.2).2.1
  choose p p1 p2 using fun x : 𝓜 => w751243.min (b' := b) (f := LieHom.id) (z := ⟨x, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2.1
  replace w120220 : ¬ Ab b'.A (Set.range q) := fun ⟨ϖ, m, t⟩ => w120220 ⟨ϖ, m, fun μ ⟨x, k, l⟩ => t μ ⟨⟨x, k⟩, funext fun i =>
    Int.cast_injective (smul_left_injective ℂ ((map_ne_zero_iff f w379032).2 (b'.sl2 i).e_ne_zero) ((w087246 ⟨x, k⟩ i ▸ ((a ⟨x, k⟩).w160708 i).1
      :).symm.trans ((l i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm)))⟩⟩
  have q0 : q ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ (w860166.2 fun y => (a ⟨x₀, m₀⟩ y).trans (by
    simp [W'.v584265 (x := z ⟨x₀, m₀⟩) fun i => by simp [w087246 _ i, e]]))
  have p0 : p ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ ((show x₀ = 0 from congrArg Subtype.val (W.v584265 (x := ⟨x₀, (hM _ m₀).1⟩) fun i =>
    (p1 ⟨x₀, m₀⟩ i).trans (by simp [e]))) ▸ zero_mem _)
  have T' := v685860 ((w939384 _ _ _ (w322225 b') (Set.forall_mem_range.2 w105579) ⟨_, ⟨_, rfl⟩, q0⟩).resolve_left w120220)
  obtain ⟨N', h'⟩ := w399549 (w322225 b') T'.1
  have key : ∀ ϖ, w404317 b.A ϖ → ∃ x, q x ≠ 0 ∧ ¬ v033979 b.A ϖ (p x) := fun ϖ m => by_contra fun n => by
    obtain ⟨w778160, l, k⟩ := v163401 (b' := b') w379032 w457948 w279730 (T'.2.1.choose 0) m
    have : ∀ x, v033979 b'.A w778160 (q x) := fun x => (em (q x = 0)).elim (fun e _ _ _ _ => by simp [e]) fun e =>
      k _ _ _ _ (a x) (p1 x) (w087246 x) (by_contra fun t => n ⟨x, e, t⟩)
    exact w120220 ⟨w778160, ⟨l, h'.w276564 (this _) q0⟩, Set.forall_mem_range.2 this⟩
  have w173738 : ¬ Ab b.A (Set.range p) := fun ⟨ϖ, m, t⟩ => (key ϖ m).elim fun x k => k.2 (t _ ⟨x, rfl⟩)
  have T := v685860 ((w939384 _ _ _ (w322225 b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left w173738)
  obtain ⟨N, h⟩ := w399549 (w322225 b) T.1
  obtain ⟨x, n, o⟩ : ∃ x, q x ≠ 0 ∧ (N (p x) (p x) = 1 ∨ (N (p x) (p x) ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) ∧
      Fintype.card (Fin r) ≤ 7 ∧ (b.A.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6) := by
    obtain ⟨y, ϖ, e, e'⟩ | ⟨l, t, k⟩ := T.2.2.2
    · have u := h.w022064 y ϖ
      rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
      replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
      exact (key ϖ ⟨fun z => by simp [z] at u, T.1.symm ▸ h.w540829 (u.trans_lt one_lt_two)⟩).imp fun x k =>
        ⟨k.1, .inl (h.w040448 u (p2 x) k.2)⟩
    · refine ⟨_, q0, .inr ⟨⟨(h.v042171 t (p2 _)).elim (fun e => by linarith) fun e => ?_, fun v u => h.v665726
        ((h.v042171 t (h.w540829 (u.trans_lt one_lt_two))).elim Eq.le fun e => ?_)⟩, l, k⟩⟩ <;> push_cast at e <;> linarith [e.1, e.2]
  obtain ⟨⟨S, s1, s2⟩, y, w223984, y2⟩ := h'.w791417 T' (w105579 x) n
  obtain ⟨F, E, e⟩ := v602423 w379032 h h' w279730 W (a x) (p1 x) (w087246 x) w223984 y2 (o.imp_right And.left)
  have w042391 : 6 ≤ Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1) := by
    refine (s1.trans (card_le_card_of_surjOn (s := {j | w' j ⬝ᵥ q x = 1}) w' fun v m => (W'.ex (s2 v m).1).elim fun j e =>
      ⟨j, mem_filter.2 ⟨mem_univ j, e ▸ (s2 v m).2⟩, e⟩)).trans ?_
    rw [← Fintype.card_subtype, ← finrank_span_eq_card ((B'.linearIndependent.comp _ Subtype.val_injective).map' f.toLinearMap
      (LinearMap.ker_eq_bot.2 w379032))]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨f.mem_range_self _,
      Module.End.mem_eigenspace_iff.2 ((a x _).trans ((congrArg f (W'.w648953 _ j)).trans (by
        rw [(w087246 x).v078602, j.2, map_smul, Int.cast_one]; rfl)))⟩))
  refine ⟨T.1, (h'.w950136 T').1.trans (w906766 b').ge, fun y m => (w962180 w379032 h h' W E fun i => w085426 _ (w279730 _ (b'.h' i).2) _ m).1,
    fun y k => (w962180 w379032 h h' W E fun i => k _ (b'.h' i).2).2, x, x.2, ?_⟩
  rcases o with o | o
  · obtain ⟨⟨t, k⟩, ν, m, l, l'⟩ := w714283 w379032 h h' W E (p1 x) o (fun z => n (funext fun i => Int.cast_injective (α := ℂ)
      ((w087246 x i).symm.trans (z ▸ E.ac _ _ _ (a x) (p1 x) i)))) (e o)
    refine ⟨ν, m, l, (Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun y u => ?_)).trans_lt (w042391.trans_lt' (by omega)), .inl ⟨⟨t, k⟩, l'⟩⟩
    exact (one_smul ℂ y).symm.trans ((Module.End.mem_eigenspace_iff.1 u.2).symm.trans (k ▸ (Submodule.mem_iInf _).1 u.1 t :))
  · obtain ⟨k, ν, m, l, l'⟩ := w735378 w379032 h h' W E T' o.2.1 o.1.2 o.2.2 (p1 x)
    exact ⟨ν, m, l, k.trans_le w042391, .inr ⟨l', (w906766 b).trans_le o.2.1⟩⟩

end w581521.LT
