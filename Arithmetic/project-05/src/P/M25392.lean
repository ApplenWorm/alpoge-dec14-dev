module
public import P.M83086
public import P.M77189
public import P.M70783
public import P.M91358
public import P.M73043

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial NumberField w439130.w966260.Core

def w520298 (δ k₁ k₂ cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : w263970 ℚ η ζ)
    (S : 𝒞.w565168 (algebraMap ℚ L) A E) (a₀ : A) (w598983 : Bool) (Ps : Finset ℕ) (w : ℕ → w682678 L) (w413114 : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ v992012 S.Θ (w q) q (w413114 q) ∧ (∀ i, v992012 (S.ρ i) (w q) q (w413114 q)) ∧
      (∀ a, w961495 (w q) q (-w413114 q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, w961495 (w q) q (-w413114 q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, w961495 (w q) q (-w413114 q) (v (𝒞.w476996 i) (S.ρ i σ))) ∧
      (∀ j, w961495 (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, w961495 (w q) q 0 (v (𝒞.w476996 i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ w413114 q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (w598983 = false → δ < q ∧ ∀ i, w581013 (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, v721114 δ (cN * (1 + ∑ q ∈ Ps, (w413114 q + 1) * Real.log q)) θ e' e vp β ∧
      (S.v169393 θ e' e vp β).v893965 k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.v169393 θ e' e vp β).w077896 T → T.v364617 k₁ k₂ → ∀ t ∈ T.w382262, w961495 (w q) q 0 t) ∧
        w628036 (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - w046811 δ w598983 * (k₁ + 1) ≤ padicValRat q β

def w267782 (δ k₁ k₂ c cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : w263970 ℚ η ζ)
    (S : 𝒞.w565168 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.w476996 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.w476996 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, v721114 δ (cN * (B + 1)) θ e' e vp β ∧ (S.v169393 θ e' e vp β).v893965 k₂ ∧
      (∀ T, (S.v169393 θ e' e vp β).w077896 T → T.v364617 k₁ k₂ → ∀ t ∈ T.w382262, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

open w371556 in
theorem w436138 (w656390 : w348885) (w143018 : w009048) (w810842 : w130921) (w638245 : w061140) (δ k₁ : ℕ) {k₂ : ℕ}
    (hk₂ : 0 < k₂) : w520298 δ k₁ k₂ (w281057 δ k₁) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ w598983 Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ w598983 = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ w046811 δ w598983 := by
    cases w598983
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [w046811, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ w046811 δ w598983 ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true w598983 with hc | hc
    · exact Or.inl (by rw [w046811, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ w966308 δ (B q) := fun i q => by
    have := hE i
    rw [w966308]
    gcongr
  choose θ w794449 w196146 _ w368208 hθ using fun i => w668660 w143018 w656390 w638245 (S.w793438 i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed w845982 he0 w681963 using fun i => w458745 w810842 w638245 (S.w793438 i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => w673445 (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.w199368 a₀).w623087 (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := w791658 δ (B q)) hA
    (by rw [w791658]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, w713276, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ w281057 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, w961495 (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.w199368 a₀).w623087 (w q) a → w961495 (w q) q (w791658 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.w199368 a₀).w623087 (w q) a → w961495 (w q) q (w791658 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := w304470 w810842 w638245 (S.w199368 a₀) Ps w B (fun q => w791658 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), w918649 k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).v915263 (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊w628036 (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, w961495 (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : w627995 (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [w627995, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := w959249 (h q hq).1 (h1.v915263 (h q hq).1)
    refine ⟨v364476.2 h2, w345346 (h q hq).1 (h1.v915263 (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (w318247 (w420050 (h q hq).1) (w787358 (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (w046811 δ w598983 : ℤ) * (k₁ + 1) + 1 ≤ w281057 δ k₁ := by exact_mod_cast w062339 δ k₁ w598983
  have ha0 : (0 : ℤ) ≤ w046811 δ w598983 := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ w046811 δ w598983 * k₁ := by positivity
  have w733795 : ∀ q, (B q : ℤ) ≤ w281057 δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (w519455 (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, w054401 Ps fun _ => w046811 δ w598983, w054401 Ps fun q => m q - w046811 δ w598983 * (k₁ + 1),
    ⟨?_, w725410 hs fun q _ => ?_, w725410 hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, w368208, he0, w713276⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(w794449 i).trans_le (by exact_mod_cast hE i), w918649 k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (w966308 δ (B q)) hδ
        rw [w791658]
        omega)) (w196146 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), w918649 k₁ (hE i) (fun q => by
        rw [w791658]
        omega) (w845982 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [w733795 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [w733795 q]
  · obtain ⟨hq', -, -, hb, w808970, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have w321072 : ∀ i σ, T.w456816 i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have w902416 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have w337609 : ∀ i σ, T.z i σ = v (𝒞.w476996 i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have w404275 : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have w695403 : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have w445233 : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have w979494 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (w046811 δ w598983 : ℤ) :=
      f₂ ▸ w378867 hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - w046811 δ w598983 * (k₁ + 1)) :=
      f₃ ▸ w378867 hs _ hq' hq
    refine w455236 T hq' hT (a := w046811 δ w598983) (B := B q) (G := δ * w966308 δ (B q))
      (N := w791658 δ (B q)) (m := m q) ((S.w199368 a₀).w623087 (w q)) (fun i => (S.w793438 i (S.s i a₀)).w623087 (w q))
      (fun i a ha => by rw [f₁]; exact S.w716808 ha i) (by rw [w791658]; omega) (hm q hq).2.2
      (fun i σ => w321072 i σ ▸ (hθ i q hq).1 σ) (fun i σ => w902416 i σ ▸ w681963 i q hq σ)
      (fun i σ => w337609 i σ ▸ ⟨fun hn => w158272 _ hn _ _ (hz₀ i), w808970 i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => w404275 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => w445233 j a ▸ ⟨fun hn => w158272 _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => w695403 a ▸ ⟨fun hn => w158272 _ hn _ _ (hm q hq).1, (hb a).1⟩) (v364476.2 w979494.le) ?_ ?_
    · refine w369678 hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [w321072, w321072]
      exact w009597 _ hn hj _ (hθ i q hq).2.2
    · refine w369678 hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [w321072, w321072]
      exact (not_le.1 (mt v364476.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [w627995, map_mul, map_pow, w979494, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (w420050 hq')]
      exact w253138 hq' (by push_cast; omega)
    · simp only [w404275]
      exact psum e q hq (he q hq)
  · rw [w773330 hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (w628036 (w q) q (v 𝒞.be (S.Θ a₀)))]

variable {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] {𝒜 : w851393 γ (σ ⊕ ν) η ζ φ} {δ k k₁ k₂ M N : ℕ}
  {D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ} {b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ}

theorem w646293 {w410163 cN : ℕ} (w162504 : w724314 𝒜 δ k 𝒜.inf w410163) (w133564 : w267782 δ k₁ k₂ (Fintype.card η + Fintype.card ζ) cN)
    (w336452 : w117238 (w575919 𝒜 δ none) k₁ k₂ D' N b) : w389610 𝒜 δ k N D' b (cN * (w410163 + 1)) := by
  intro J c t L _ _ _ ϑ τ h w167635 hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := w162504 J c t L ϑ w167635
  obtain ⟨w577380, w556183, w388651⟩ := hτ τ
  have w513829 : 1 ≤ J := w167635.size.1
  have hD : (w149447 𝒜 𝒜.inf c t).D ≠ 0 := w167635.w765667.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.w139685 c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.w456816 i a₀, hΘ]
    exact w669041 c t _ ϑ
  have w107972 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (w294026 c t)) / (((w149447 𝒜 𝒜.inf c t).D : ℚ) : L) =
        w634623 c (w851393.v749107 t L) x P / w294026 c (w851393.v749107 t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact w669041 c t P x) (w145125 c t 𝒜.D)
  have w989778 : ∀ j, ‖τ (aeval (S.Θ a₀) ((w149447 𝒜 𝒜.inf c t).y j) / (((w149447 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (w107972 _ ϑ)).le.trans (hy j)
  have w470140 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((w149447 𝒜 𝒜.inf c t).w476996 i) /
      (((w149447 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (w107972 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (w149447 𝒜 𝒜.inf c t).be / (((w149447 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.v996149 c t ϑ 𝒜.inf := by
    rw [hΘ]; exact w107972 _ ϑ
  obtain ⟨θ, e', e, vp, β, w201916, w319278, w092569, hβ⟩ :=
    w133564 L η ζ A E (w149447 𝒜 𝒜.inf c t) S a₀ τ (w410163 * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh w577380 w556183 w388651 w989778 w470140
  have w795580 : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (w201916.1 p hp).1
  have key : (cN : ℝ) * (w410163 * J + 1) ≤ ((cN * (w410163 + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg w410163 : (0 : ℝ) ≤ w410163)]
  have w814361 : β ≠ 0 := fun h0 => w319278.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨w063226 θ e' e vp β, fun v => ?_, by simpa [w063226] using w814361, ?_, fun t' w536946 w568858 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [w063226]
      split_ifs
      · exact ((w201916.1 (θ i) (by simp)).2 l).trans key
      · exact ((w201916.1 (e' i) (by simp)).2 l).trans key
    · exact ((w201916.1 e (by simp)).2 l).trans key
    · simp only [w063226]
      split_ifs
      · exact w201916.2.1.trans key
      · exact w201916.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [w063226] using this
  · have w535100 := w990478 (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => w795580 _ (by simp)) (fun i => w795580 _ (by simp)) (w795580 _ (by simp)) t' w536946 w568858
    obtain ⟨-, hCS⟩ := w336452 L (w294026 c fun l => (t' l : L))
    obtain ⟨w047304, hunit⟩ := hCS A E (w535100.w883369 (S.v169393 θ e' e vp β))
    have w348546 : w294026 c (fun l => (t' l : L)) D' ≠ 0 := w047304 ((w535100.w023851 _ k₂).2 w319278)
    refine ⟨fun h0 => w348546 (by rw [← w145125, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, w604799, w112801, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 w348546)
    have w287887 : r a ∈ T.w382262 := hrange ▸ Set.mem_range_self a
    have hb := w092569 T ((w535100.w180221 _ T).1 w604799) w112801 (r a) w287887
    have hra : ((w294026 c t' (b a) / w294026 c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, w145125, w145125, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ w348546)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg w410163 : (0 : ℝ) ≤ w410163)]

namespace v686540

theorem w439312 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (w294026 c t) = w294026 c (fun l => (t l : L)) := by
  rw [w862074]; congr 1

theorem w669041 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (w294026 c t)).eval₂ (algebraMap ℚ L) x = w634623 c (fun l => (t l : L)) x P := by
  rw [eval₂_map, w439312]; rfl

theorem w577546 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ w373012 ν ζ φ δ → ℚ) (ht : t' ∘ w570199 = t) :
    (w294026 c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (w570199 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (w294026 c t) := by
  subst ht
  rw [w439312]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [w294026]
  · rcases i with g | l <;> simp [w294026, w570199]

theorem w553644 (w785301 : w212787) (w451368 : w968437) {g : φ} {w459056 cN : ℕ} (hS : w724314 𝒜 δ k g w459056)
    (hN : w520298 δ k₁ k₂ cN) (w336452 : w117238 (w575919 𝒜 δ (some g)) k₁ k₂ D' N b) :
    w331637 𝒜 δ k k₁ N g D' b (cN * (1 + w459056 + k)) := by
  intro J c t L _ _ _ ϑ Ps w w167635 w077374 hPs
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, w295866, hfin, -⟩ := hS J c t L ϑ w167635
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → w682678 L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.w139685 c t ϑ g i := fun i => by
    rw [← S.w456816 i a₀, hΘ]; exact w669041 c t (𝒜.w456816 g i) ϑ
  obtain ⟨θ, e', e, vp, β, w898539, w319278, hq⟩ := hN L η ζ A E (w149447 𝒜 g c t) S a₀ (𝒜.w598983 g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) w167635.field.1 hA hE
    w167635.w765667.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨w430579, hyv, w525928, w652731⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p w430579
      rw [hw' p]
      refine ⟨w430579, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(w652731 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (w294026 c t)) / ((w294026 c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, w698159, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.w476996 g i).map (w294026 c t)) /
          ((w294026 c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, w698159, zpow_zero, map_one]; exact w525928 i
      · rw [hx i]; exact (w652731 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + w459056 + k) : ℕ) : ℝ) * J := by
    have w147088 := w785301 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact w077374
    rw [← sub_nonneg]
    have w513829 := w167635.size.1
    have w133564 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (w147088.trans w295866) hsum) w133564,
      mul_le_mul_of_nonneg_left w513829 w133564]
  refine ⟨w924487 δ θ e' e vp β, fun v => ?_,
    fun h0 => w319278.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((w898539.1 (θ i) (by simp)).2 k).trans hH
      · exact ((w898539.1 (e' i) (by simp)).2 k).trans hH
    · exact ((w898539.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact w898539.2.1.trans hH
      · exact w898539.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (w294026 c t)) / ((w294026 c t 𝒜.D : ℚ) : L) = 𝒜.v996149 c t ϑ g := by
      rw [hΘ]; exact w698159 c t (𝒜.be g) 𝒜.D ϑ
    have w330382 := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at w330382
    rw [← hbv]; exact w330382
  · have w795580 : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (w898539.1 a ha).1
    have hSI : (w575919 𝒜 δ (some g)).w601227 (w294026 c fun l => (t' l : L))
        ((w149447 𝒜 g c t).v169393 θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (w577546 c t t' ht) 𝒜.D
        vp := (w213689 c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (w213689 c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := w177937 c t t' ht 𝒜.W
        be := w177937 c t t' ht (𝒜.be g)
        e := w270245 _ _ (fun k => MvPolynomial.X (Sum.inr (w238639 (σ := σ) (some g) (.inr (.inl k)))))
          e (w795580 e (by simp)) fun k => (w213689 c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => w177937 c t t' ht (𝒜.y g j)
        w456816 := fun i => w177937 c t t' ht (𝒜.w456816 g i)
        w646542 := fun i => w177937 c t t' ht (𝒜.w646542 g i)
        w476996 := fun i => w177937 c t t' ht (𝒜.w476996 g i)
        θ := fun i => w270245 _ _
          (fun k => MvPolynomial.X (Sum.inr (w238639 (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (w795580 _ (by simp))
          fun k => (w213689 c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => w270245 _ _
          (fun k => MvPolynomial.X (Sum.inr (w238639 (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (w795580 _ (by simp))
          fun k => (w213689 c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := w336452 L (w294026 c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.v169393 θ e' e vp β).w384272 hSI)
    have w840537 := hgen (w263970.w565168.w040304 hSI _ w319278)
    have hχ : ∀ P, w294026 c (fun l => (t' l : L)) P = ((w294026 c t' P : ℚ) : L) := fun P => by
      rw [← w478079, eq_ratCast]
    have w008639 : w294026 c t' D' ≠ 0 := fun h => w840537 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, w363919, w034648, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr w840537)
    refine ⟨w008639, fun p hp a => ?_⟩
    have w415612 := (hq p (Finset.mem_image_of_mem _ hp)).1 T (w263970.w565168.w489225 hSI _ w363919) w034648 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at w415612
    have hra : r a = ((w294026 c t' (b a) / w294026 c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast w008639)), mul_comm]
      exact h1
    rw [hra] at w415612
    by_cases hx0 : w294026 c t' (b a) / w294026 c t' D' ^ N = 0
    · simp [hx0]
    · exact (w451368 L (w p) p 0 _ (hPs p hp).1 hx0).mp w415612

def w885196 (e : ℕ → ℕ) (G : ℕ) : ℕ := w281057 G G * (1 + e G + G)
def w599081 (e : ℕ → ℕ) (G : ℕ) : ℕ := w911306 G G G * (e G + 1)

theorem w967039 (w785301 : w212787) (w451368 : w968437) (w656390 : w348885) (w143018 : w009048) (w810842 : w130921)
    (w638245 : w061140) {e : ℕ → ℕ} (hS : w768956 e) : w023548 (w885196 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G g D' b hA hG hk₂ w336452 J c t L _ _ _ ϑ Ps w w167635 hsum hPs
  obtain ⟨Y, h₁, h₂⟩ := w553644 w785301 w451368 (hS γ σ ν η ζ φ 𝒜 δ k G g hA (by omega))
    (w436138 w656390 w143018 w810842 w638245 δ k₁ hk₂) w336452 J c t L ϑ Ps w w167635 hsum hPs
  refine ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans w167635.size.1)), h₂⟩
  unfold w885196 w281057
  gcongr <;> omega

theorem w800399 (w180920 : w109401) {e : ℕ → ℕ} (hS : w768956 e) : w969866 (w599081 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G D' b hA hG hk₂ w336452 J c t L _ _ _ ϑ τ h w167635 hh hy hz
  obtain ⟨Y, h₁, h₂, h₃, h₄⟩ := w646293 (hS γ σ ν η ζ φ 𝒜 δ k G _ hA (by omega)) (w789506 w180920 δ k₁ k₂ _ hk₂) w336452
    J c t L ϑ τ h w167635 hh hy hz
  have le : ((w911306 δ k₂ (Fintype.card η + Fintype.card ζ) * (e G + 1) : ℕ) : ℝ) ≤ w599081 e G := by
    refine Nat.cast_le.2 ?_
    unfold w599081 w911306
    gcongr <;> omega
  exact ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans w167635.size.1)), h₂, h₃, fun t' a a' =>
    ⟨(h₄ t' a a').1, fun i => ((h₄ t' a a').2 i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le (by positivity)))⟩⟩

end v686540
end w439130.w966260.Loc
