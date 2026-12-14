import P.M83199

noncomputable section

namespace w439130.w705092.w151119.w438592.v100749.w169653

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]

private def w009045 (W : Submodule K L) (A : Subalgebra K L) (w456188 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W)
    (f : A) : W →ₗ[K] W where
  toFun q := ⟨f * q, w456188 f f.2 q q.2⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_smul_comm]

theorem w406154 (W Z : Submodule K L) (A : Subalgebra K L) (B : Set L) (hB : B.Finite)
    (w739831 : B ⊆ W) (hW : W ≤ Z ⊔ Submodule.span K B) (hZW : Z ≤ W)
    (w456188 : ∀ f ∈ A, ∀ q ∈ W, f * q ∈ W) (w142865 : ∀ f ∈ A, ∀ q ∈ Z, f * q ∈ Z)
    (w018716 : ∀ f ∈ A, f ≠ 0 → ∀ q ∈ W, ∃ q' ∈ W, f * q' - q ∈ Z) (hA : ¬ Module.Finite K A) :
    W ≤ Z := by
  set Z' : Submodule K W := Z.comap W.subtype
  set w053045 : Set W := {x | (x : L) ∈ B}
  have hBs : w053045.Finite := hB.preimage (Subtype.val_injective.injOn)
  have w477261 : Submodule.span K (Z'.mkQ '' w053045) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x⟩ -
    obtain ⟨z, hz, y, hy, hxy⟩ := Submodule.mem_sup.mp (hW x.2)
    have hyx : y = (x : L) - z := by rw [← hxy]; ring
    have w072924 : y ∈ W := hyx ▸ W.sub_mem x.2 (hZW hz)
    have w102701 : W.subtype '' w053045 = B := by
      ext b
      exact ⟨fun ⟨c, hc, hcb⟩ => hcb ▸ hc, fun hb => ⟨⟨b, w739831 hb⟩, hb, rfl⟩⟩
    have hy' : y ∈ (Submodule.span K w053045).map W.subtype := by
      rw [← Submodule.span_image, w102701]; exact hy
    obtain ⟨y', w870785, w852334⟩ := hy'
    have hx : Z'.mkQ x = Z'.mkQ y' := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show ((x - y' : W) : L) ∈ Z
      have : ((x - y' : W) : L) = z := by
        simp only [Submodule.coe_sub]; rw [show (y' : L) = y from w852334, hyx]; ring
      rw [this]; exact hz
    change Z'.mkQ x ∈ _
    rw [hx, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem w870785
  have : Module.Finite K (W ⧸ Z') := by
    rw [Module.finite_def, ← w477261]
    exact Submodule.fg_span (hBs.image _)
  let Ψ : A →ₗ[K] Module.End K (W ⧸ Z') :=
    { toFun := fun f => Z'.mapQ Z' (w009045 W A w456188 f) (fun q hq => w142865 f f.2 q hq)
      map_add' := fun f g => by
        ext q
        simp [w009045, add_mul]
        rfl
      map_smul' := fun c f => by
        ext q
        simp [w009045]
        rfl }
  have w441061 : LinearMap.ker Ψ ≠ ⊥ := by
    intro h
    exact hA (Module.Finite.of_injective Ψ (LinearMap.ker_eq_bot.mp h))
  obtain ⟨f, hf, w029106⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w441061
  intro q hq
  obtain ⟨q', w082384, hq'⟩ := w018716 f f.2 (by simpa using w029106) q hq
  have h0 : Ψ f (Z'.mkQ ⟨q', w082384⟩) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
  have hfq : f * q' ∈ Z := by
    have := (Submodule.Quotient.mk_eq_zero Z').mp h0
    simpa [Z', Submodule.mem_comap, w009045] using this
  simpa using Z.sub_mem hfq hq'

end w439130.w705092.w151119.w438592.v100749.w169653
