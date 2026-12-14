import P.M57578

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w380002
open Matrix Module w581521.w063846
open w810138.F (w357546 w373349)
open w581521.L (w229411)
open w581521.v286093 (w828154 w529582 w898133)

theorem w673965 {n : ℕ} {N : ℤ} (A : w427199 n ℤ) {w : w295602 n ℤ} (h : ∀ j, N ∣ w j) (i : Fin n) : N ∣ (A *ᵥ w) i := by
  unfold mulVec dotProduct
  exact Finset.dvd_sum fun j _ => (h j).mul_left _

theorem w118672 (w485162 : F.w814132) (w599009 : F.w997614) (w331580 : F.w410663) {D : w063846} {U V : w508236 D.n} {x y : w295602 D.n ℝ} (ht : D.v970510 U y)
    (hn : D.w496948 V x) (s : D.v460018 U y ⊆ w059429 (D.w499190 3) (D.v460018 V x)) (r : finrank ℚ V ≤ finrank ℚ U) :
    ∃ γ ∈ D.w499190 3, V.map (w430843 γ).mulVecLin = U ∧ v089970 γ '' D.v460018 V x = D.v460018 U y := by
  obtain ⟨γ, a, h⟩ := (w331580 D V x hn).2 3 U y ht.1 s
  obtain ⟨b, e, -⟩ := v286093.v159054 w229411 w599009 (v905798 a) hn
  rw [e] at h
  obtain rfl := Submodule.eq_of_le_of_finrank_le (((w485162 D U y).2 ht).2.2 _ _ b h) ((w543474 γ V).le.trans r)
  exact ⟨γ, a, rfl, e.trans (w898133 (h (w529582 ht.1.1)).2).symm⟩

theorem w130284 (base : w006228) (alg : w655437) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w331580 : F.w410663) (c2 : F.w171972) (k : K)
    (m0 : v132643) (tr : w756489) (w905775 : w790561) (w550517 : w930921) : w825489 := by
  intro D T σ y y' u U co m ht
  have rk : ∀ {σ a b u} {V V' : w508236 D.n}, T.w180751 σ a b u → v743419 u V V' → finrank ℚ V ≤ finrank ℚ V' := fun m c =>
    let ⟨_, w, _⟩ := (m0 D T _ _ _ _ m).1; (k D _ _ w _ _ c).1
  obtain ⟨U', ht', r, d, w995028⟩ : ∃ U', D.v970510 U' y' ∧ finrank ℚ U' = finrank ℚ U ∧ D.w457948 U' y' = D.w457948 U y ∧
      T.w730679 σ u (D.v460018 U y) (D.v460018 U' y') := by
    obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
    obtain ⟨u', m', fl⟩ := v037707 m0 m
    obtain ⟨U₁, x₁, _, _, t₁, -, m₁, k₁, s₁⟩ := w550517 D T σ.symm y' y u' U y co m' ht
    obtain ⟨U₂, x₂, _, _, t₂, -, m₂, k₂, s₂⟩ := w550517 D T σ y y' u U₁ x₁ co m t₁
    have z := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U y ht.1
    have z₁ := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U₁ x₁ t₁.1
    have ch := (tr D 3 _ θ 𝒯 three_pos dvd_rfl b T _ _ _ _ co m' _ z₁.1.1).2.2.2
    rw [← fl 3 three_pos] at s₁ ch
    have s₀ : w059429 (D.w499190 3) (D.v460018 U y) ⊆ w373349 (flip (T.w202300 σ u 3)) (w059429 (D.w499190 3) (D.v460018 U₁ x₁)) := fun p a =>
      (T.tot 3 σ y y' u three_pos dvd_rfl m p (w368519 z.1.1 a)).imp fun _ r => ⟨s₁ ⟨p, a, r⟩, r⟩
    have r₁ := rk m₁ k₁
    have r₂ := rk m₂ k₂
    obtain ⟨γ, a, e₀, e⟩ := w118672 w485162 w599009 w331580 ht t₂.1 (((w828154 _ _).trans s₀).trans s₂) (r₂.trans r₁)
    rw [← w471515 (S := D.v460018 U₂ x₂) a, e] at s₂
    rw [← s₀.antisymm s₂] at ch
    obtain ⟨δ, a', h, w995028⟩ := w905775 D T σ y y' u U₁ x₁ _ co m t₁.1 (w529582 ht.1.1) (fun _ => And.left)
      (w924829 D U y ht.1).2.2.2.2.2.2.2.1 fun p a => s₀ (w828154 _ _ a)
    obtain ⟨c, e', d, -, t⟩ := w599009 D D _ U₁ x₁ ((w229411 D 3).2 δ (v905798 a')) t₁.1
    rw [← v286093.w555126, e'] at h w995028
    exact ⟨_, ((w485162 D _ _).2 (t t₁)).1 y' h, (w543474 δ U₁).trans (r₁.antisymm (e₀ ▸ (w543474 γ U₂).trans_le r₂)),
      ((w497427 D _ _ c).1 y' h).2.trans (d.trans (z₁.2.symm.trans ((congrArg sSup ch.symm).trans z.2))), w898133 h.2 ▸ w995028⟩
  refine ⟨U', ht', ?_, r, d, fun x a => ?_⟩
  · obtain ⟨V, x'', x, v, t, hg, m₂, k₂, s⟩ := w550517 D T σ y y' u U' y' co m ht'
    obtain ⟨γ, a, rfl, e⟩ := w118672 w485162 w599009 w331580 ht t.1 (fun p a => let ⟨q, b, r⟩ := w995028 3 three_pos p a
      s ⟨q, w828154 _ _ b, r⟩) ((rk m₂ k₂).trans r.le)
    rintro N p A ⟨s, s1, s2⟩
    obtain ⟨_, b, w, m₁, c⟩ := w995028 N p _ (e.subset ⟨x'', w529582 t.1.1, rfl⟩)
    obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x'' x v m₂).2.1 γ a _ w m₁
    obtain ⟨B, w747348, w583709⟩ := k₂ N p (γ⁻¹.1 *ᵥ A) (by
      rwa [v286093.w680328, ← s2, mulVecLin_apply, mulVec_mulVec, w430843, (L.w619373 γ).2, one_mulVec])
    refine ⟨β.1 *ᵥ B, (c2 D U' y' β a' ht' (hg.2 β a' b)).1.le ⟨_, w747348, (v286093.w680328 _ B).symm⟩, fun i => ?_⟩
    have := dvd_add (w983224 (w917721 (w587449 (w125699 c) w608540) (c' N p)) (γ⁻¹.1 *ᵥ A) i)
      (w673965 β.1 w583709 i)
    rwa [mulVec_mulVec, Units.mul_inv_cancel_right, ← Pi.add_apply, mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel] at this
  obtain ⟨q, -, v, m₀, -⟩ := w995028 1 one_pos x a
  obtain ⟨Y, -, h⟩ := w810138.w047994.w913018 ((w331580 D U' y' ht'.1).1 {q} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m₀).2.1)
    isCompact_singleton) (fun Y n => ∃ β ∈ D.w499190 3, v089970 β⁻¹ '' D.v460018 U' y' = Y ∧ v089970 β q ∈ D.v460018 U' y' ∧ w217210 n (β.1 * v n) (u n))
    (fun Y n n' p d ⟨β, a, e, b, c⟩ => ⟨β, a, e, b, w917721 (w587449 w608540 ((T.wf _ _ _ _ m₀).2.2.2.1 n n' p d))
      (w917721 (w825642 d c) (w125699 ((T.wf _ _ _ _ m).2.2.2.1 n n' p d)))⟩) fun n p => by
      obtain ⟨z, b, w, m₁, c⟩ := w995028 n p x a
      obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x q v m₀).2.1 1 (one_mem _) z w (by rwa [v286093.v834731])
      exact ⟨_, ⟨⟨β⁻¹, v905798 (inv_mem a'), rfl⟩, q, ⟨_, b, w107979 β q⟩, rfl⟩, β, a', rfl, b,
        w917721 (w125699 (c' n p)) (by rwa [Units.val_one, mul_one])⟩
  obtain ⟨β, a', e, b, -⟩ := h 1 one_pos
  refine ⟨_, b, _, ((m0 D T σ x q v m₀).2.2.1 β a').1, fun N p => ?_⟩
  obtain ⟨β', a'', e', -, c⟩ := h N p
  have := w587449 (w608540 (A := (β * β'⁻¹).1)) c
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right] at this
  exact ⟨_, mul_mem a' (inv_mem a''), by rw [L.w963817, e', w758089 e], this⟩

end w581521.w234091.w380002
