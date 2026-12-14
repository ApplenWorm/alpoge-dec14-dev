module
public import P.M64109

@[expose] public section

namespace w439130.w611278.v160468

variable {p g n n' : ℕ} {ι B S R K J L σ A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : w194980 g n n' ι B S R K}

namespace w194980.w428298

variable (μ : 𝒟.w428298 J L) (y : R →+* A)

private theorem w368243 (ω ω' : 𝒟.w382262) :
    μ.v157218 y (ω + ω') = μ.v157218 y ω + μ.v157218 y ω' := by
  ext l; simp [v157218]

private theorem w685659 (t : R) (ω : 𝒟.w382262) : μ.v157218 y (t • ω) = y t • μ.v157218 y ω := by
  ext l; simp [v157218]

private theorem w410856 {κ : Type} (s : Finset κ) (ω : κ → 𝒟.w382262) :
    μ.v157218 y (∑ i ∈ s, ω i) = ∑ i ∈ s, μ.v157218 y (ω i) := by
  ext l; simp [v157218]

end w194980.w428298

private theorem w829055 [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (w733848 : w155399) (hT : v652689) {f' : σ → B} {W' : B}
    (F' : w114334 ℤ f' W') {δ : B → R} {w226659 : Fin g → 𝒟.w382262} {w778160 : σ → Fin g → 𝒟.w382262}
    (hδ : w221475 p 𝒟.base 1 δ) (hF' : 𝒟.w909234 p F' δ w226659 w778160) {ε : R} {j : B → R}
    {w453093 : Fin g → 𝒟.w382262} (hj : w221475 p 𝒟.base ε j) (w837517 : 𝒟.w026080 p ε j w453093) (a : Fin g) :
    ∃ z : 𝒟.v124024 n, 𝒟.base W' ^ p • w453093 a =
      ε • w226659 a + ∑ s, j (f' s) • w778160 s a + 𝒟.v690442 z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, w554030⟩ := w733848 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.v419109 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.w900221 p 𝒟.base δ) (F'.w293335 p 𝒟.base))
    (Option.elim · w226659 w778160) ε j w453093 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) w837517.v419109
    (by simp [w194980.w556910.v419109, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [w194980.w556910.v419109, Fintype.sum_option] using
        w554030 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [w194980.w556910.w786458] at hz
  simpa [w194980.w556910.v419109, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

theorem w866519 : w552835 := by
  intro w733848 hT hML hMI p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ _ 𝒟 μ f f' W W' F F' δ
    w287526 w226659 ϖ w778160 y η β γ hr hδ hF hF' hη
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero])
  obtain ⟨hb, w998640, -, -, w554030⟩ := w733848 p B R σ f W F 𝒟.base δ hδ
  have hd := w554030 A y 1 η hη
  have hdiag (t : A) (v : Fin g → L → A) :
      μ.w774583 y β γ (fun a => t • v a) = t ^ g * μ.w774583 y β γ v := by
    simpa [Matrix.diagonal_apply, ite_smul] using
      hML g n n' r ι B S R K J L A 𝒟 μ y β γ v (Matrix.diagonal fun _ => t)
  rw [w194980.w428298.w160236, w194980.w428298.w160236, pow_mul, pow_mul, ← hdiag,
    ← hdiag]
  refine hMI g n n' r ι B S R K J L A 𝒟 μ y β γ _ _ hr fun a => ?_
  obtain ⟨z₀, hz₀⟩ := w829055 w733848 hT F' hδ hF' hb hF.1 a
  choose z hz using fun i => w829055 w733848 hT F' hδ hF' (w998640 i) (hF.2 i) a
  have hv₀ := congrArg (μ.v157218 y) hz₀
  have w573381 := fun i => congrArg (μ.v157218 y) (hz i)
  simp only [w194980.w428298.w368243, w194980.w428298.w685659, w194980.w428298.w410856,
    map_pow, zero_smul, zero_add] at hv₀ w573381
  have hsum : y (𝒟.base W) ^ p • ∑ s, η (f' s) • μ.v157218 y (w778160 s a) =
      ∑ s, y (F.w900221 p 𝒟.base δ (f' s)) • μ.v157218 y (w778160 s a) +
        ∑ i, η (f i) • ∑ s, y (F.w293335 p 𝒟.base i (f' s)) • μ.v157218 y (w778160 s a) := by
    simp_rw [Finset.smul_sum, smul_smul, hd, one_mul, add_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_comm
  have key : y (𝒟.base W') ^ p • (μ.v157218 y (w287526 a) + ∑ s, η (f s) • μ.v157218 y (ϖ s a)) -
      y (𝒟.base W) ^ p • (μ.v157218 y (w226659 a) + ∑ s, η (f' s) • μ.v157218 y (w778160 s a)) =
      μ.v157218 y (𝒟.v690442 z₀) + ∑ i, η (f i) • μ.v157218 y (𝒟.v690442 (z i)) := by
    rw [smul_add, smul_add, hsum, Finset.smul_sum, hv₀]
    simp_rw [smul_comm (y (𝒟.base W') ^ p) (η _), w573381, smul_add, Finset.sum_add_distrib]
    abel
  rw [key]
  exact add_mem (Submodule.subset_span ⟨z₀, rfl⟩)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z i, rfl⟩))

end w439130.w611278.v160468
