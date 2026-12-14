import P.M83250
import P.M94827
import P.M89814
import P.M09232
set_option autoImplicit false

open w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix
namespace w249175.P.v174850
variable {g : ℕ}

theorem v642264 {a : V (Fin g)} (h : a ∈ w433119 g) : ∃ l, w502884 l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by ext <;> simp [w502884]⟩
  | add _ _ _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨l + l', by ext <;> simp [w502884]⟩
  | neg _ _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [w502884]⟩

theorem int {a b : V (Fin g)} (h : a ∈ w433119 g) (k : b ∈ w433119 g) : ∃ n : ℤ, sym a b = n := by
  obtain ⟨l, rfl⟩ := v642264 h
  obtain ⟨l', rfl⟩ := v642264 k
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [sym, w502884, dotProduct]⟩

theorem v343061 {b : V (Fin g)} {n : ℕ} (z : n ≠ 0) (h : n • b ∈ w433119 g) : ∃ a, w123946.v382633 a = b := by
  obtain ⟨l, e⟩ := v642264 h
  have z' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨(fun i => l.1 i / n, fun i => l.2 i / n), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have : (l.1 i : ℝ) = n • b.1 i := congrFun (congrArg Prod.fst e) i
    simp [w123946.v382633, this, z']
  · have : (l.2 i : ℝ) = n • b.2 i := congrFun (congrArg Prod.snd e) i
    simp [w123946.v382633, this, z']

theorem v253188 {a : V (Fin g)} (h : ∀ b, sym a b = 0) : a = 0 :=
  Prod.ext (dotProduct_self_eq_zero.1 (by simpa [sym] using h (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [sym] using h (a.2, 0)))

end w249175.P.v174850

open w249175 w249175.P.v174850 in
theorem w249175.P.v454453 (w124499 : w249175.w778952) (w774495 : w249175.w370870) (w131841 : w249175.w549248) (alg : w249175.w655437) (w582676 : w249175.w385617) (w715738 : w249175.w188430) : w249175.w776300 := by
  intro K _ A m c s T _ x τ ρ p ψ _ f C ind ⟨N, hN, w942729⟩ P
  obtain ⟨H, ϑ, w589363, hs, ne, val, inj, -⟩ := s.emb.w456816
  have w925231 := s.emb.base
  have w592866 : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ}, w421579 Ω → Function.Surjective (w443008 Ω) := fun q => q.w867373.elim fun E e => e ▸ E.surjective
  have w687516 : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ} {N : Matrix (Fin h) (Fin A.dim) ℂ} {ϑ : (Fin A.dim → ℂ) → w529675 (Fin h) 4 → ℂ}, w421579 Ω →
      (∀ z b, w443008 Ω b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • v821038 4 Ω b) → ∀ z, ϑ z ≠ 0 := fun q v z => by
    obtain ⟨b, r⟩ := w592866 q _
    obtain ⟨κ, k, t⟩ := v z b r
    rw [t]
    exact smul_ne_zero k (q.w937067 ⟨2, rfl⟩ (by norm_num) b)
  obtain ⟨E, hE⟩ := s.emb.tr.sg.w867373
  have w855738 : ∀ z, w443008 s.X.Ω (E.symm z) = z := fun z => (congrFun hE _).symm.trans (E.apply_symm_apply z)
  have hb : ∀ l ∈ s.Λ, ∃ b ∈ w433119 _, w443008 s.W b = N *ᵥ l := fun l m => (w592866 s.w457948.sg (N *ᵥ l)).imp fun b q =>
    ⟨(QuotientAddGroup.eq_zero_iff b).1 ((ind N hN l 0 b ((w925231.ker.1 l).2 m) q).symm.trans (by rw [map_zero, map_zero])), q⟩
  obtain ⟨H', w769879, w672343, hs', v'⟩ := w131841 _ _ s.Λ s.W N s.w457948.sg hb
  have hz : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = sym (E.symm z) (E.symm w) := fun z w => by rw [← hs, w855738, w855738, v229546]
  obtain ⟨Ω, N', n, sg, dt, n0, w456038, w475049, h2⟩ := w124499 _ s.Λ ((16 * C + 1) • H - H') w925231.w502884 (v592540 (16 * C) (w589363.v585129 w925231.w502884 fun e => ne 0 (congrFun e 0)).1 (fun z q =>
      E.symm.map_eq_zero_iff.1 (v253188 fun b => by rw [← E.symm_apply_apply b, ← hz, q, dotProduct_zero, Complex.zero_im])) w672343.w735293 fun z => by
      obtain ⟨b, r⟩ := w592866 s.w457948.sg (N *ᵥ z)
      obtain ⟨b', r'⟩ := w592866 s.w457948.sg (N *ᵥ (Complex.I • z))
      have t := w942729 (E.symm z) (E.symm (Complex.I • z)) b b' (by rw [w855738, w855738]) (by rw [w855738, r]) (by rw [w855738, r'])
      refine (hs' _ _ _ _ r' r).trans_le ?_
      rw [hz]
      push_cast
      linarith) fun l q l' q' => by
    obtain ⟨b, o, r⟩ := hb l q
    obtain ⟨b', o', r'⟩ := hb l' q'
    obtain ⟨i, e⟩ := int o o'
    obtain ⟨i', e'⟩ := int (s.emb.tr.ker.1 ((s.emb.w779923.1 (E.symm l)).1 ((w855738 l).symm ▸ q))) (s.emb.tr.ker.1 ((s.emb.w779923.1 (E.symm l')).1 ((w855738 l').symm ▸ q')))
    have t := hs' _ _ _ _ r r'
    rw [v229546] at t
    refine ⟨(16 * C + 1) * i' - 16 * i, ?_⟩
    rw [v229546, (v957874 _ _ _ _ _).2, t, hz, e, e']
    push_cast
    ring
  obtain ⟨E', w745764⟩ := sg.w867373
  obtain ⟨j, hj⟩ : ∃ j : V (Fin A.dim) →+ w632472 (w691979 A) s.e, ∀ a, j a = s.j (E.symm (N' *ᵥ w443008 Ω a)) :=
    ⟨AddMonoidHom.mk' (fun a => s.j (E.symm (N' *ᵥ w443008 Ω a))) fun a b => by rw [← w745764, map_add, mulVec_add, map_add, map_add], fun _ => rfl⟩
  have w271445 : ∀ a, j a = 0 ↔ N' *ᵥ w443008 Ω a ∈ s.Λ := fun a => by rw [hj, ← s.emb.w779923.1, w855738]
  obtain ⟨U, t, w, N₀, ex, d₀, h₀⟩ := s.emb.tr.exp
  obtain ⟨M, _, X, π, e, -⟩ := w774495 K (w691979 A) s.e s.ε _ Ω j s.w457948.ex ⟨s.emb.tr.dim, sg, ⟨fun a h => w456038 a ((w271445 a).1 h), n, n0, fun l h => (w271445 _).2 (w475049 l h)⟩,
    U, t, w, N₀ * N', ex, (det_mul N₀ N').trans_ne (mul_ne_zero d₀ dt), fun a => by rw [hj, h₀, w855738, mulVec_mulVec]⟩
  obtain ⟨-, T', _, x', τ', ρ', p'⟩ := w715738 _ s.e Ω X.c s.ε X.θ (e ▸ X.w457948)
  have w136914 : ∀ z, N' *ᵥ (N'⁻¹ *ᵥ z) = z := fun z => by rw [mulVec_mulVec, mul_nonsing_inv _ dt.isUnit, one_mulVec]
  obtain ⟨H₂, w161866, w995381, hs₂, v₂⟩ := w131841 _ _ s.Λ Ω N'⁻¹ sg fun l m => (w592866 sg _).imp fun b q => ⟨w456038 b (by rwa [q, w136914]), q⟩
  have al := alg _ _ s.e s.Λ s.u w925231 _ _ H H₂ ϑ w161866 s.y w589363 w995381 (fun z => ⟨ne z, w687516 sg v₂ z⟩) val inj fun z i i0 q => by
    obtain ⟨b, r⟩ := w592866 sg (N'⁻¹ *ᵥ z)
    obtain ⟨κ, -, k⟩ := v₂ z b r
    obtain ⟨a, rfl⟩ := v343061 (b := b) i0 (w456038 _ (by rwa [← w745764, map_nsmul, w745764, r, mulVec_smul, w136914]))
    obtain ⟨c', k'⟩ := p'.val _ _ (p'.tor a)
    exact ⟨κ * c', x' (τ' a), by rw [k, k', smul_smul]⟩
  choose z hz' using w925231.w069986
  choose c' y hy using fun a => al _ a (hz' a)
  have q := w582676 _ _ s.e s.Λ s.u w925231 _ _ _ H' H₂ H (x ∘ f) y s.y 16 (16 * (16 * C + 1)) ⟨w769879, w672343, w687516 s.w457948.sg v', fun z a o => by
      obtain ⟨b, r⟩ := w592866 s.w457948.sg (N *ᵥ z)
      obtain ⟨κ, -, k⟩ := v' z b r
      obtain ⟨c', k'⟩ := p.val _ _ (ind N hN z a b o r)
      exact ⟨κ * c', by rw [k, k', smul_smul]; rfl⟩⟩ ⟨w161866, w995381, w687516 sg v₂, fun w a o => by
      obtain ⟨χ, -, k⟩ := w995381.w443008 (w - z a) ((w925231.ker.1 _).1 (by simpa using s.u.sub_mem o (hz' a)))
      have := k (z a)
      rw [add_sub_cancel, hy, smul_smul] at this
      exact ⟨_, this⟩⟩ ⟨ϑ, w589363, ne, val⟩ (by
      have : H₂ = 16 • ((16 * C + 1) • H - H') := w249175.P.v174850.ext fun z w => by
        obtain ⟨b, r⟩ := w592866 sg (N'⁻¹ *ᵥ z)
        obtain ⟨b', r'⟩ := w592866 sg (N'⁻¹ *ᵥ w)
        refine (hs₂ _ _ _ _ r r').trans ?_
        rw [(v957874 _ _ 0 _ _).1, h2, r, r', w136914, w136914, v229546, Nat.cast_ofNat]
      rw [this, smul_sub, mul_smul, add_sub_cancel]) P
  have r : w626589 (ht ∘ x ∘ f) P = w626589 (ht ∘ x) (f P) := by simp only [w626589, Function.comp_apply, map_nsmul]
  rw [r] at q
  push_cast at q
  linarith
