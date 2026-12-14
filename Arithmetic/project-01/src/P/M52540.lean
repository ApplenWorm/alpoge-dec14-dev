import P.M42459
import P.M12672
import P.M11525
import P.M51337
set_option autoImplicit false

open w239205.T w242173.K MvPolynomial w249175.P.Sub in
theorem w249175.P.v121055 : w249175.w456900 := by
  intro g G _ e Λ u bs I _ H ϑ y U n w589363 ne val inj n0 sp w005232
  obtain ⟨k, Λ', f, le, w420966⟩ := bs.w314679
  refine eq_top_iff.2 fun z _ => (Submodule.span_le (p := U.restrictScalars ℝ)).2 (v651521 bs.w502884.1 fun x m => ?_) (bs.w502884.2.ge trivial)
  by_contra! no
  have w570428 : 2 * n ≠ 0 := by omega
  obtain ⟨z₀, rfl⟩ : ∃ z₀, (2 * n) • z₀ = x := ⟨((2 * n : ℕ) : ℂ)⁻¹ • x, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 w570428)]⟩
  obtain ⟨b, hb⟩ := bs.tor z₀ _ w570428 m
  obtain ⟨T, _, t, t1, t2⟩ := v500975 (U := U) bs.w502884.1 n0
  obtain ⟨B, cc, hB⟩ := w115587 sp
  have w443008 : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, ϑ z = c • ϑ w := fun z w h => (w589363.w443008 _ h).elim fun χ p => ⟨_, (congrArg ϑ (add_sub_cancel w z).symm).trans (p.2 w)⟩
  have w161593 : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, c ≠ 0 ∧ e ∘ y a ≠ 0 ∧ ϑ z = c • e ∘ y a := fun z a h => (val z a h).imp fun c q =>
    ⟨(smul_ne_zero_iff.1 (q ▸ ne z)).1, (smul_ne_zero_iff.1 (q ▸ ne z)).2, q⟩
  have cn : v144735 (J := Unit) (ι := fun _ => Fin k) Set.univ fun _ (w : U) => f w :=
    ⟨isOpen_univ, isPreconnected_univ, fun _ => w605986 isOpen_univ (w420966.diff.comp U.subtypeL.differentiable).differentiableOn, fun w _ _ => w420966.ne _,
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => (w420966.inj _ _).2 (le h.2)⟩⟩, fun w _ s h => (h ()).elim fun c q =>
        Subtype.ext (w420966.w729444 w s c ((congrArg (· s) ((w420966.diff (U.subtypeL w)).hasFDerivAt.comp w U.subtypeL.hasFDerivAt).fderiv).symm.trans q))⟩
  obtain ⟨c₀, -, w277002, w779527⟩ := w161593 _ _ hb
  have key : ∀ i, ∃ q : MvPolynomial I ℂ, eval (e ∘ y b) q ≠ 0 ∧ ∀ (w : U) (P : I → ℂ) (c s : ℂ), P ≠ 0 → P = c • ϑ (t i + w) → eval (s • P) q = 0 := fun i => by
    obtain ⟨S, hS⟩ := cn.w916092 (J := Unit) (ι := fun _ => I) (f := fun _ (w : U) => ϑ (t i + w))
      (fun _ => w605986 isOpen_univ (w589363.diff.comp (U.subtypeL.differentiable.const_add (t i))).differentiableOn) (fun w _ _ => ne _)
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => w443008 _ _ (by rw [add_sub_add_left_eq_sub]; exact h.2), fun _ => (w420966.inj _ _).2 (le h.2)⟩⟩
    obtain ⟨c, r, hr, w575353⟩ : ∃ c : Unit → ℂ, ∃ r ∈ S, eval₂ (RingHom.id ℂ) (fun x => c x.1 * (e ∘ y b) x.2) r ≠ 0 := by
      by_contra! h
      obtain ⟨w, -, h⟩ := (hS (fun _ => e ∘ y b) fun _ => w277002).1 h
      obtain ⟨c, h⟩ := h ()
      refine no _ (add_mem (nsmul_mem (inj z₀ (t i + w) (c₀ * c) (w779527.trans ((congrArg _ h).trans (smul_smul _ _ _)))) n) (t1 i)) ?_
      rw [show (2 * n) • z₀ - 2 • (n • (z₀ - (t i + w)) + n • t i) = (2 * n) • (w : Fin g → ℂ) by module]
      exact nsmul_mem w.2 _
    obtain ⟨q, hq⟩ := w479638 (fun x : Σ _ : Unit, I => x.2) (c ()) r
    refine ⟨q, (hq _).trans_ne w575353, fun w P c' s P0 h => (hq _).trans ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hS (fun _ => P) fun _ => P0).2 ⟨w, trivial, fun _ => ⟨c', h⟩⟩ (fun _ => c () * s) r hr
  choose q w087246 w105579 using key
  obtain ⟨S, s1, s2⟩ := w576292 e (∏ i, q i)
  refine Finset.prod_ne_zero_iff.2 (fun i _ => w087246 i) ((map_prod _ _ _).symm.trans (s1 _ fun p hp => ?_))
  rw [← eval₂_comp, map_eq_zero]
  by_contra p0
  obtain ⟨d, φ, f1, f2⟩ := v489398 p p0
  refine f1 (w005232 b d φ ?_)
  rintro a ⟨z, l, m, hu, hU⟩
  obtain ⟨i, w, h⟩ := t2 z l m hU
  obtain ⟨c, hc⟩ := w443008 _ _ h
  obtain ⟨c', c0, a0, w986238⟩ := w161593 _ _ hu
  refine f2 _ fun s => s2 (s • y a) ?_ p hp
  rw [map_prod, show (fun j => e ((s • y a) j)) = e s • e ∘ y a from _root_.funext fun j => map_mul e _ _]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (w105579 i w _ (c'⁻¹ * c) _ a0 (by rw [mul_smul, ← hc, w986238, inv_smul_smul₀ c0]))
