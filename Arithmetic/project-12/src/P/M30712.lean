import P.M31026
import P.M07930
import P.M02490

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {v w : Valuation F Γ}
theorem w285450 : (w257818 D u).Finite := (w411942 u).union
  (((Set.finite_range fun q : Fin 4 × Fin 4 => v407895 D (u q.1 / u q.2)).union
    (Set.toFinite {v778588 D u ^ 4, (∏ i, u i) ^ 3})).subset (by
      rintro g (⟨i, j, rfl⟩ | h)
      exacts [Or.inl ⟨(i, j), rfl⟩, Or.inr h]))
theorem w407076 (e : v.IsEquiv w) {i : Fin 4} (h : v (u i) = n746359 v u) : w (u i) = n746359 w u :=
  w312799.2 fun j => (e _ _).1 (w312799.1 h j)
theorem w638691 (hu : ∀ i, u i ≠ 0) (w573381 : w877358 K v) (hw : w877358 K w) (e : v.IsEquiv w) {s t : F} (hs : w875373 (v s) = 1)
    (ht : w875373 (w t) = 1) (i : Fin 4) : v121985 v u i = v121985 w u i := by
  have s0 : s ≠ 0 := fun z => by simp [z, w802239] at hs
  have key : ∀ g, g ≠ 0 → v g ≤ 1 → w875373 (w g) = w875373 (v g) * w875373 (w s) := fun g w586492 h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((w714754 w573381).1 h)
    have a : w875373 (v g) = w875373 (v (s ^ n)) := by rw [map_pow, w650837 (w893465 v s0).ne', hs, hn, mul_one]
    rw [le_antisymm ((e _ _).1 ((w931963 w573381 w586492 (pow_ne_zero n s0)).2 a.ge))
      ((e _ _).1 ((w931963 w573381 (pow_ne_zero n s0) w586492).2 a.le)), map_pow, w650837 (w893465 w s0).ne', hn]
  have a := key t (fun z => by simp [z, w802239] at ht) (e.le_one_iff_le_one.2 ((w714754 hw).2 (by omega)))
  have b : w875373 (w s) = 1 := Int.eq_one_of_mul_eq_one_left
    ((w714754 hw).1 (e.le_one_iff_le_one.1 ((w714754 w573381).2 (by omega)))) (a.symm.trans ht)
  obtain ⟨k, hk⟩ := w571666 v u
  rw [v121985, v121985, ← w407076 e hk, ← hk, ← w752792 (hu i) (hu k), ← w752792 (hu i) (hu k), key _ (div_ne_zero (hu i) (hu k))
    (by rw [map_div₀, div_le_one₀ (w893465 v (hu k))]; exact w312799.1 hk i), b, mul_one]
theorem w798624 (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : v121985 v (u ∘ σ) i = v121985 v u (σ i) := by
  rw [v121985, w877134]; rfl
end

theorem w465234 (w174531 : w081144) (w226452 : w631531) : w647741 := by
  intro hG hQ hR hE hY K F _ _ _ _ _ D u s hD hC hA f
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨v, w573381, j, hj⟩ : ∃ v : Valuation F Γ, w877358 K v ∧ ∃ j, v (u 0) < v (u j) := by
    by_contra c
    choose k hk using fun j => hD.const (u j / u 0) fun v w573381 => by
      rw [map_div₀, div_le_one₀ (w893465 v (s.ne 0))]; exact le_of_not_gt fun z => c ⟨v, w573381, j, z⟩
    obtain ⟨i, j, h⟩ := s.w727026
    exact h (by rw [← div_div_div_cancel_right₀ (s.ne 0), hk, hk, ← map_div₀, Derivation.map_algebraMap])
  have hk : ∀ i l, ∃ c : K, v (u i) = v (u l) → v (v407895 D (u i / u l) - algebraMap K F c) < 1 := fun i l => by
    by_cases a : v (u i) = v (u l)
    · have b : v (u i / u l) = 1 := by rw [map_div₀, a, div_self (w893465 v (s.ne l)).ne']
      exact (w208215.w205218.w674535 hC w573381 (div_ne_zero (s.ne 0) (s.ne j))
        (by rwa [map_div₀, div_lt_one₀ (w893465 v (s.ne j))]) (y := v407895 D (u i / u l))
        (by rw [v407895, map_div₀, b, div_one]; exact hD.reg v w573381 _ b.le)).imp fun _ z _ => z
    · exact ⟨0, fun z => (a z).elim⟩
  choose k hk using hk
  have w548667 : ∀ σ : Equiv.Perm (Fin 4), w985607 K (u ∘ σ) fun _ e => e = 0 ∨ 7 ≤ e := fun σ w a b i => by
    rw [w798624]; exact f w a b _
  choose T₀ w298886 hT using fun σ : Equiv.Perm (Fin 4) => w226452 hE K F D _ (s.v639631 σ) hC (w548667 σ) (k (σ 2) (σ 3))
  obtain ⟨B, T, w953869, w155911, w747348, w583709, t1, t2⟩ : ∃ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite ∧
      (∀ δ q, (T δ q).Finite) ∧ (∀ σ : Equiv.Perm (Fin 4), w257818 D (u ∘ σ) ⊆ B) ∧ (∀ m, w902096 ((k 1 3)⁻¹ • D) (v324100 m u) ∈ B) ∧
      (∀ δ q, w317680 D u (k 1 3) (k 2 3) δ ⊆ T δ q) ∧ ∀ (σ : Equiv.Perm (Fin 4)) δ q, w606219 D δ q (u ∘ σ) ⊆ T δ q ∧
        v013067 D δ (u ∘ σ) ⊆ T δ q ∧ T₀ σ ⊆ T δ q :=
    ⟨(⋃ σ : Equiv.Perm (Fin 4), w257818 D (u ∘ σ)) ∪ Set.range fun m => w902096 ((k 1 3)⁻¹ • D) (v324100 m u),
      fun δ q => w317680 D u (k 1 3) (k 2 3) δ ∪ ⋃ σ : Equiv.Perm (Fin 4), w606219 D δ q (u ∘ σ) ∪ (v013067 D δ (u ∘ σ) ∪ T₀ σ),
      (Set.finite_iUnion fun _ => w285450).union (Set.finite_range _), fun δ _ => (w866361 _ _ δ).union
        (Set.finite_iUnion fun σ => (w749994 _ _).union ((w749994 _ _).union (w298886 σ))),
      fun σ _ h => Or.inl (Set.mem_iUnion.2 ⟨σ, h⟩), fun m => Or.inr ⟨m, rfl⟩, fun _ _ _ h => Or.inl h,
      fun σ _ _ => ⟨fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inl h⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inl h)⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inr h)⟩)⟩⟩
  obtain ⟨C, ⟨l, hl⟩, w345994⟩ := hA B T w953869 w155911
  have w277002 : ∀ σ : Equiv.Perm (Fin 4), w559789.v929462 (u ∘ σ) ⊆ B := fun σ _ h => w747348 σ (Or.inl h)
  have ub : ∀ i, u i ∈ B := fun i => w277002 1 (Or.inl ⟨i, rfl⟩)
  obtain ⟨x0, d0, v', e', hv'⟩ := w345994 v w573381 (by_contra fun c => hj.not_ge ((w931963 w573381 (s.ne j) (s.ne 0)).2 (by
    rw [not_not.1 fun z => c ⟨_, ub 0, z⟩, not_not.1 fun z => c ⟨_, ub j, z⟩])))
  have e : v.IsEquiv v' := Valuation.isEquiv_iff_val_le_one.2 (e' _)
  have v0 : v' (u 0) < n746359 v' u := (w046069 _ _ _).lt_of_ne fun z => hj.not_ge (w312799.1 (w407076 e.symm z) j)
  have hk' : ∀ i l, v' (u i) = v' (u l) → v' (v407895 D (u i / u l) - algebraMap K F (k i l)) < 1 := fun i l a =>
    e.lt_one_iff_lt_one.1 (hk i l (le_antisymm ((e _ _).2 a.le) ((e _ _).2 a.ge)))
  have key : ∀ x d w, w222322 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d w → ∀ i, v121985 w u i = 0 ∨ v121985 w u i = 8 := by
    by_cases z : w381277 D (C.S C.root).w579066 u
    · obtain ⟨i, hi⟩ := z
      obtain ⟨σ, w118748, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
          w559789.o153732 D (C.S C.root).w579066 (u ∘ σ) < w559789.f670928 D (C.S C.root).w579066 (u ∘ σ) :=
        ⟨Equiv.swap 1 i.succ, Equiv.swap_apply_of_ne_of_ne (by decide) i.succ_ne_zero.symm, hi.trans_eq (w627610 _ _ _).symm⟩
      obtain ⟨L, Θ, h⟩ := hR K F D _ (s.v639631 σ) (w548667 σ) B (w277002 σ) (C.mono fun δ q => (t2 σ δ q).1) C.root hσ
      replace h : ∀ y, w582286 (u ∘ σ) (C.S y) L Θ ∧ w594461 (u ∘ σ) (C.S y) L Θ := h
      have := (hT σ B T C L Θ (w747348 σ) (fun δ q => (t2 σ δ q).2) h
        ⟨x0, d0, v', hv', by rwa [w877134, Function.comp_apply, w118748], hk' _ _⟩).resolve_right fun c =>
          hY K F D _ (s.v639631 σ) (w548667 σ) B (w747348 σ) (C.mono fun δ q => (t2 σ δ q).2.1) L Θ fun x => ⟨(h x).1, c x⟩
      intro x d w hw i
      simpa only [w798624, Equiv.apply_symm_apply] using this x d w hw (σ.symm i)
    · have C1 : ∀ δ q, w606219 D δ q u ⊆ T δ q := fun δ q => (t2 1 δ q).1
      have bu : w559789.v929462 u ⊆ B := w277002 1
      obtain ⟨w597550, L, w763331, w736987, hL⟩ := w174531 hG hQ K F D u s f B bu (C.mono C1) ⟨C.root, z⟩
      obtain ⟨x, mv⟩ := (C.mono C1).w727026 s bu
      obtain ⟨E, θ, η, t, h⟩ := w879437 s f (fun m => ⟨ub m, w583709 m⟩) t1 hl ⟨⟨x, (C.v680926 s bu x).some⟩, mv⟩
        (fun e m a i => w597550 e.1 e.2 m i a) w763331 w736987 hL (e0 := ⟨x0, d0⟩) hv' v0 (hk' 1 3) (hk' 2 3)
      exact fun x d w hw => h.w222408 (e := ⟨x, d⟩) hw
  rintro w hw ⟨t, ht⟩ i
  by_cases c : ∃ g ∈ B, w875373 (w g) ≠ 0
  · obtain ⟨x, d, w', a, b⟩ := w345994 w hw c
    obtain ⟨t', ht'⟩ := b.2.1
    rw [w638691 s.ne hw b.1 (Valuation.isEquiv_iff_val_le_one.2 (a _)) ht ht']
    exact key x d w' b i
  · obtain ⟨n, hn⟩ := w571666 w u
    left
    rw [v121985, ← hn, not_not.1 fun z => c ⟨_, ub i, z⟩, not_not.1 fun z => c ⟨_, ub n, z⟩, sub_self]

end w439130.w165290
