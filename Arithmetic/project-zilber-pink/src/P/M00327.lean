import P.M44171

set_option autoImplicit false
noncomputable section
namespace w581521.w245920.A
open Matrix Complex PadicInt
open w692049 (w793557)

theorem w900318 (w133875 : w194293) (tor : H.w804198) (w127399 : w851932.w969626) (good : w851932.w101002) (w740230 : w315102) (w823946 : w989905) (w754151 : w397094) (S : w911996)
    (cyc : G.w862748 S) (w157664 : w380013.w007045 S) (con : w538605 S) : w851953 S := fun D w996693 y k w660186 r w575353 => by
  obtain ⟨g, c, ζ, z, w157664⟩ := w157664 D w996693
  obtain ⟨c', ζ', z', con⟩ := con D w996693
  obtain ⟨K', c'', _, c0, cyc⟩ := cyc D w996693 g.𝔱 _ ⟨g.w641148.1, fun b => (g.w641148.2.1 b).trans
    (forall₂_congr fun a _ => by rw [L.w605519, neg_eq_zero])⟩
  have le : D.v804134 D.y₀ ≤ g.𝔱 := sInf_le g.w641148.1.2
  have cm : D.w296332 D.y₀ := ⟨g.w641148.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.w641148.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K₁, -, w413455, -, hK₁, -⟩ := tor D _ cm
  obtain ⟨K, _, w988597, w993349⟩ : ∃ K : Top.w559729, FiniteDimensional ℚ K ∧ K₁ ≤ K ∧ K' ≤ K := ⟨K₁ ⊔ K', inferInstance, le_sup_left, le_sup_right⟩
  have hK := fun i j => And.imp (@w988597 _) (@w988597 _) (hK₁ i j)
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, w314287, w113447⟩ := (good D (S.C D)).1 k y w660186
  haveI := w660186.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := w127399 (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have w641148 : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have w646542 : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have w079641 : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have w166225 : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := w157664 p v (by omega) one.1 (fx _ (w646542 _ (.inl rfl)))
  obtain ⟨u, w606797, w198964⟩ := w823946.1 p e.toLoc
  have w857491 : w353565 u e.w := fun x => by rw [w606797]; exact e.w285451 x
  have w510753 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    w370625 w133875 u (by omega) (by rw [w606797]; exact one.2 a ha)
  have w217705 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := w510753 a ha; exact (u.hj b).1
  obtain ⟨w350125, w302158⟩ := w740230 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (w754151 D (S.C D) p w350125 w302158).1 u y ⟨w660186.1, w217705 _ (l1 w660186.2.2.1), fun i j => w217705 _ (l1 (w660186.2.2.2 i j))⟩
  obtain ⟨w930615, t₀, -⟩ := (w754151 D (S.C D) p w350125 w302158).1 u _ ⟨h₀.1, w217705 _ (w079641 h₀.2.2.1), fun i j => w217705 _ (w079641 (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ : ∃ ε : ℤˣ, ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : w427199 D.n ℤ_[p]), w855840 σ z → w704268 (S.C D) σ D.y₀ D.y₀ a → (v729306 a).map u.j =
      1 + (u.j z.1.1 ^ ε.1 - 1) • D.v132842 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀ := ⟨-1, fun σ h z a c m => by
    simpa using cyc p u (Nat.not_dvd_of_pos_of_lt c0 (by omega)) (w606797 ▸ one.mono (w993349.trans w166225)) σ h z a c m⟩
  have e₀ : w930615 = (-ε) • I • v337716 D.y₀ := by
    obtain ⟨-, ρ, mk, w460362, a⟩ := t₀
    obtain ⟨p1, p2, w042049, w182631, w682313⟩ := w314679 h₀.1
    have f := fun σ h => cyc σ h _ _ (w603272 σ) (mk σ h)
    have m1 := fun i j => w510753 _ (w166225 (hK i j).1)
    have w066881 := fun i j => w510753 _ (w166225 (hK i j).2)
    have w247127 := wt w302158 u w460362 _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have w187560 := wt w302158 u w460362 _ (-ε) w066881 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, w042049, w182631, mul_one]; module
    have w850106 := wt w302158 u w460362 (1 - D.v132842 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (w066881 i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, w042049, w182631, mul_one, one_mul, zpow_zero]; module
    apply L.w304938 (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.w758509, L.w758509]
    rw [sub_mul, sub_mul, one_mul, w247127, w187560] at w850106
    show _ = _ • I • D.w046811 D.y₀
    rw [← w682313]; push_cast at w850106 ⊢
    linear_combination (norm := module) w850106
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.w883369.w602365.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w w350125 Q _ y w930615 θ (by omega) (by rw [w606797]; exact one.1) (w510753 _ (w646542 _ (.inr rfl))) w857491 w302158 q ⟨i, ch⟩
      (w642268 w857491 (by rw [w606797]; exact w113447 p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, w460362, a⟩ := t
    obtain ⟨x, x1, w838305⟩ := w380013.w288477 k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact w302158.loc u {x} ρ Q ⟨v784864 u x1, w460362.2.1, fun σ h τ h' => w460362.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, w747348, w583709⟩ := w460362.2.2.2 η h; ⟨b, w747348, fun σ h => w583709 σ (s h)⟩⟩
      fun σ h => v σ _ (w838305 σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end w581521.w245920.A
