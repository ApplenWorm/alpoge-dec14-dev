import P.M23736
import P.M02850

noncomputable section
namespace w439130.w611278.w732448
open NumberField w681870 Module w439130.w611278.Dual w561494 w439130.w276051 w439130.w276051.w395789 w439130.w276051.w215278

theorem w340833 {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField L] {A : w864268 L} {g : ℕ}
    (hg : A.dim = g) (m : w219925 L A.v777681 g) (hm : m.v703907) {𝒢 𝒩 : w611878 A (𝓞 L)}
    (h : w481522 𝒢) (hN : 𝒩.w119823 ∨ 𝒩 = 𝒢) (H : ℝ) :
    w249072 m (𝒩.w036980 (m.w876779 L A.v777681)) H ↔ w002538 m H := by
  subst hg
  obtain hN | rfl := hN
  swap
  · exact w184467 L A m 𝒩 hm (.inl h) H
  obtain ⟨F, _, _, ψ, hψ, w511153, bound⟩ := w723506 L A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 L)) (𝓞 L) := IsLocalization.self bot_le
  obtain ⟨B, -⟩ := w150362.w687197 _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have rank : finrank A.v777681 Ω[A.v777681⁄L] = A.dim := by
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  rw [w306826.w562150 L (𝓞 L) ⊥ A 𝒩 (.inl hN) _ rank]
  have ne := w925483 L _ F _ ψ hψ _ m w511153
  refine ⟨w973737 _ L _ m _ H (w161278 L _ F _ ψ hψ _ m w511153) ne subset_rfl, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 L) L :=
    { carrier := w170831 L (𝓞 L) (m.w876779 L A.v777681)
      zero_mem' := fun _ _ _ => by rw [map_zero, zero_smul]; exact w087402.w783390 _
      add_mem' := fun ha hb O s r => by
        rw [map_add, add_smul]; exact w087402.w084006 (ha O s r) (hb O s r)
      smul_mem' := fun r c hc O s hR => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact w087402.w123169 (fun _ hx _ hy => O.mul_mem hx hy) (hR r) (hc O s hR) }
  refine w366587 L _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ne)
    (fun c hc => bound 𝒢 (.inl h) c fun z => ?_) st
  obtain ⟨O, hO, e, hR⟩ := w965191 L (𝓞 L) ⊥ A 𝒢 z
  rw [e]
  exact w044064 L _ _ O _ rank hO fun O' w494166 le => hc O' w494166 fun r => le (hR r)

theorem w154831 (q : v162989) : w170821 := by
  intro K L _ _ A m b A' _ hm hC 𝒢 𝒩 hG hN
  let _ : Algebra K L := b.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨-, m₀, hm₀, -⟩ := w627143 L A'
  obtain ⟨F, _, _, ψ, hψ, -⟩ := w723506 L A' m₀ hm₀
  set φ := algebraMap A.v777681 A'.v777681 with hφ
  have low := w009575 K _ F _ _ (w654503.w284717 hC hψ) _ m.coeff fun j => m.coord j
  have high := w009575 L _ F _ ψ hψ _ (φ m.coeff) fun j => φ (m.coord j)
  obtain ⟨w892533, w752815⟩ := (w566188 K _ _).1 m
  have bL := high.1.2 (low.1.1 w892533)
  have c₀ : (m.coeff : A.v777681) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have c₁ := (map_ne_zero φ).2 c₀
  obtain ⟨m', hf, hx⟩ := ((w566188 L _ _).2 _ _ bL c₁).1
  have hs (s : L →+* ℂ) : m'.w484065 s = m.w484065 (s.comp b) := by
    let _ := s.toAlgebra
    obtain ⟨σ, e⟩ : ∃ σ : AlgebraicClosure ℚ →+* ℂ, σ.comp (algebraMap L _) = s :=
      ⟨_, (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[L] ℂ).comp_algebraMap⟩
    rw [← w752815, ← ((w566188 L _ _).1 m').2, hf, funext hx, ← e]
    exact (high.2 bL c₁ σ).symm.trans (low.2 w892533 c₀ σ)
  have form (L' E : Type) [Field L'] [Field E] [Algebra L' E] [Algebra A.v777681 E] [Algebra A'.v777681 E]
      (h : ∀ x, algebraMap _ E (φ x) = algebraMap _ E x) : m'.w876779 L' E = m.w876779 L' E := by
    simp only [w219925.w876779, hf, hx, h]
  have deg (L' : Type) [Field L'] [NumberField L'] (s : Set L') (H : ℝ) : w249072 m' s H ↔ w249072 m s H := by
    unfold w249072
    simp only [hs]
    rw [← w654503.w946352 (L := L) fun t => Real.log (m.w484065 t).toReal / 2]
    rfl
  have dim : A'.dim = A.dim := by simpa using m₀.isTranscendenceBasis.cardinalMk_eq m'.isTranscendenceBasis
  have key (H : ℝ) : w249072 m (𝒩.w036980 (m.w876779 L A'.v777681)) H ↔ w002538 m H := by
    rw [← deg, ← form L _ fun _ => rfl, w340833 dim m' (fun s => hs s ▸ hm _) (q L A' 𝒢 hG) hN]
    refine ⟨(w898377 _ K L _ _ φ m m' hC hx hf hs).2 H, fun ⟨L₁, _, _, a, h⟩ => ?_⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := w654503.w181075 (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, fun L' E _ _ _ _ _ c hc => ?_⟩
    let _ : Algebra A.v777681 E := ((algebraMap A'.v777681 E).comp φ).toAlgebra
    have := w654503.w284717 hC hc
    rw [RingHom.comp_assoc, show i.comp b = _ from hi, ← RingHom.comp_assoc] at this
    exact (deg _ _ _).2 (form L' E (fun _ => rfl) ▸ h L' E (c.comp i₁) this)
  obtain ⟨S, hS⟩ := (w627143 K A).1
  obtain ⟨I, I₀, hI, -⟩ := (key _).2 (w637567 0 K A S hS m hm)
  have ici : ∃ d, ∀ H, w249072 m (𝒩.w036980 (m.w876779 L A'.v777681)) H ↔ d ≤ H :=
    ⟨_, fun H => ⟨fun ⟨_, _, e, h⟩ => SetLike.coe_injective (e.trans hI.symm) ▸ h, fun h => ⟨I, I₀, hI, h⟩⟩⟩
  obtain ⟨d, hd⟩ := ici
  have : w512736 m = d := (congrArg sInf (Set.ext fun H => (key H).symm.trans (hd H))).trans csInf_Ici
  exact this ▸ hd

theorem w235024 : w545183 fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm =>
  have h := w637567 n K A S hS m hm
  have w700060 : IsGLB (w483221 m) _ := isGLB_csInf ⟨_, h⟩ ((w021630 K A m hm).imp fun _ h => h.2)
  ⟨w700060, w700060.1 h⟩

end w439130.w611278.w732448
