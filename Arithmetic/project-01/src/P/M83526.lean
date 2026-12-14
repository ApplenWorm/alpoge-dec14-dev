module

public import P.M64109

@[expose] public section

namespace w439130.w611278.v160468

open Matrix

theorem w594881 : w673684 := by
  intro w513829 hT hL hI p _ g n n' r ι B S R K B' S' R' K' J L σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    𝒟 w767104 φ μ μ' u v f W F δ w287526 ϖ δ' w778160 β γ hr hc hδ hF w472162 w010919
  set w := φ.w830426 (𝒟.base W) ^ p with hw
  let Φ : w767104.w382262 →ₗ[R'] L → R' := LinearMap.pi fun l => μ'.form l
  have hΦ : ∀ ω, μ'.v157218 (RingHom.id R') ω = Φ ω := fun _ => rfl
  have w107972 : ∀ ω, μ.v157218 φ.w830426 ω = v • Φ (φ.push ω) := by
    intro ω; ext l; simp [w194980.w428298.v157218, hc.2, Φ]
  have hdiff : ∀ j, μ.v157218 φ.w830426 (𝒟.v690442 (μ.func j)) =
      (v * u) • μ'.v157218 (RingHom.id R') (w767104.v690442 (μ'.func j)) := by
    intro j
    have hz : (⟨φ.onFun (μ.func j), φ.w624573 (μ.func j).2⟩ : w767104.v124024 n) =
        u • μ'.func j := Subtype.ext (hc.1 j)
    rw [w107972, φ.w356212, hz, map_smul, map_smul, hΦ, smul_smul]
  have w554030 : ∀ b, w * δ' b = φ.w830426 (F.w900221 p 𝒟.base δ b) +
      ∑ i, δ' (f i) * φ.w830426 (F.w293335 p 𝒟.base i b) := fun b => by
    simpa using (w513829 p B R σ f W F 𝒟.base δ hδ).2.2.2.2 R' φ.w830426 1 δ' w472162 b
  have hT' := hT p g n n' ι B S R K B' S' R' K' (Option σ) 𝒟 w767104 φ
    (fun i => i.elim (𝒟.base W ^ p) fun _ => 0)
    (fun i => i.elim (F.w900221 p 𝒟.base δ) (F.w293335 p 𝒟.base))
    (fun i => i.elim w287526 ϖ) 1 δ' w778160 (fun i => i.elim 1 fun s => δ' (f s)) w
    (fun i => by cases i; exacts [hF.1, hF.2 _]) w010919 (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, w554030 b])
  set U : Fin g → L → R' := fun a => Φ (φ.push (w287526 a)) + ∑ s, δ' (f s) • Φ (φ.push (ϖ s a))
  set N : Matrix (Fin g) (Fin g) R' := Matrix.of fun c a => w * φ.matrix c a ^ p
  have hmem : ∀ a, U a - (fun a => ∑ c, N c a • μ'.v157218 (RingHom.id R') (w778160 c)) a ∈
      Submodule.span R' (Set.range fun z => μ'.v157218 (RingHom.id R') (w767104.v690442 z)) := by
    intro a
    obtain ⟨z, hz⟩ := hT' a
    have h1 : ∑ c, N c a • Φ (w778160 c) = U a + Φ (w767104.v690442 z) := by
      simpa [N, U, Fintype.sum_option, map_sum, map_smul, mul_smul, Finset.smul_sum]
        using congrArg Φ hz
    simp only [hΦ, h1, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨z, rfl⟩)
  have hcol : MvPolynomial.eval₂ φ.w830426 (fun i => δ' (f i)) (μ.polynomial β γ w287526 ϖ) =
      v ^ g * (v * u) ^ r * μ'.w774583 (RingHom.id R') β γ U := by
    have hM : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim
        (fun a => μ.v157218 φ.w830426 (w287526 a) + ∑ s, δ' (f s) • μ.v157218 φ.w830426 (ϖ s a))
        (fun b => μ.v157218 φ.w830426 (𝒟.v690442 (μ.func (β b)))) j (γ i)) =
        Matrix.of fun i j => Sum.elim (fun _ => v) (fun _ => v * u) j *
          Matrix.of (fun i j : Fin g ⊕ Fin r => Sum.elim U
            (fun b => μ'.v157218 (RingHom.id R') (w767104.v690442 (μ'.func (β b)))) j (γ i))
            i j := by
      ext i (a | b)
      · simp [U, w107972, Finset.mul_sum, mul_add, mul_left_comm]
      · simp [hdiff]
    rw [w194980.w428298.w160236, w194980.w428298.w774583, hM, det_mul_row,
      Fintype.prod_sum_type]
    simp [w194980.w428298.w774583]
  have w557112 : N.det = w ^ g * φ.matrix.det ^ p := by
    have : N = w • (frobenius R' p).mapMatrix φ.matrix := by ext c a; simp [N, frobenius_def]
    rw [this, det_smul, Fintype.card_fin, ← RingHom.map_det, frobenius_def]
  rw [hcol, hI g n n' r ι B' S' R' K' J L R' w767104 μ' (RingHom.id R') β γ U _ hr hmem, hL, w557112, hw,
    ← pow_mul]
  ring

end w439130.w611278.v160468
