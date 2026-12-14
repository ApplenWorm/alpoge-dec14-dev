module
public import P.M46543
public import P.M58566
public import P.M25666
public import P.M73365
import P.M29589
import P.M10997
import P.M45958

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma w839442 {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun q : ℕ × ℕ => f q.1 * g q.2) (a * b) := by
  have h1 : Summable fun k => ‖f k‖ := summable_norm_iff.2 hf.summable
  have h2 : Summable fun k => ‖g k‖ := summable_norm_iff.2 hg.summable
  have h3 : Summable fun q : ℕ × ℕ => f q.1 * g q.2 := summable_mul_of_summable_norm h1 h2
  exact hf.mul hg h3

private lemma w076961.w579199 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (τ σ : ℍ) :
    HasSum (fun q : ℕ × ℕ => ((∑ i, ∑ i', m ψ i i' * β i q.1 * β i' q.2 : w012249 p) : ℂ) *
      Function.Periodic.qParam p τ ^ q.1 * Function.Periodic.qParam p σ ^ q.2)
      (Function.Periodic.qParam p τ ^ A * Function.Periodic.qParam p σ ^ A * (n * R ψ τ σ)) := by
  set T : ℂ := Function.Periodic.qParam p τ
  set U : ℂ := Function.Periodic.qParam p σ
  have w917417 : ∀ i i', HasSum
      (fun q : ℕ × ℕ => ((β i q.1 : ℂ) * T ^ q.1) * ((β i' q.2 : ℂ) * U ^ q.2))
      ((T ^ A * b i τ) * (U ^ A * b i' σ)) := by
    intro i i'
    have hF : HasSum (fun k => (β i k : ℂ) * T ^ k) (T ^ A * b i τ) := (hR.expansion i).2 τ
    have hG : HasSum (fun k => (β i' k : ℂ) * U ^ k) (U ^ A * b i' σ) := (hR.expansion i').2 σ
    have h := w839442 hF hG
    simpa only using h
  convert hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun i' _ =>
    (w917417 i i').mul_left (m ψ i i' : ℂ) using 1
  · funext q
    push_cast
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [hR.tensor ψ τ σ hψ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open w648450 in
theorem w480266 (w144036 : w341627) (w445303 : w032589) (w513829 : w207341)
    (w376242 : w205310) {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (w214667 : W₂.Δ ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P₁ : w478571 F L W₁ p ι ζ)
    (P₂ : w478571 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0)
    (h₁ : 0 < -w698702 v (w420111 W₁) ∧ -w698702 v (w420111 W₁) < p)
    (h₂ : 0 < -w698702 v (w420111 W₂) ∧ -w698702 v (w420111 W₂) < p)
    {Ω : Type} [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ))
    (κ : w012249 p →+* L) (hκ : ∀ z, ι (κ z) = z) {c : ℕ → ℤ}
    (hc : w935909 1 1 w949631 fun i => (c i : ℂ)) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ x₁ x₂ : Ω,
      ν x₁ = (((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W₁) : ℤ) / p : ℝ) : WithTop ℝ) →
      ν x₂ = (((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W₂) : ℤ) / p : ℝ) : WithTop ℝ) →
      (∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ' : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (w420111 W₁)) * x₁ ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₁ ^ (p * i))) →
      (∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ' : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (w420111 W₂)) * x₂ ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₂ ^ (p * i))) →
      ∃ h₁ h₂ : SL(2, ℤ), w087859 P₁.e ν κ x₁ h₁ Λ ∧ w087859 P₂.e ν κ x₂ h₂ Λ ∧
        ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
          ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
            w146322 ((algebraMap L Ω).comp κ) (fun a a' => ∑ i, ∑ i',
              m (h₂.1.map ((↑) : ℤ → ZMod p) * ψ * (h₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
                β i a * β i' a') x₁ x₂ D) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let red : SL(2, ℤ) →* SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have w418967 : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = (red γ).1 := fun γ => rfl
  have hmul : ∀ M M' : SL(2, ZMod p), M.1 * M'.1 = (M * M').1 := fun _ _ => rfl
  have hinv : ∀ M : SL(2, ZMod p), M.1⁻¹ = M⁻¹.1 := fun M =>
    Matrix.inv_eq_left_inv (by rw [hmul, inv_mul_cancel]; rfl)
  have w557112 : ∀ M M' : SL(2, ZMod p), (M.1 * ψ * M'.1).det = t := fun M M' => by
    rw [Matrix.det_mul, Matrix.det_mul, M.2, M'.2, hψ, one_mul, mul_one]
  have w713276 : ∀ (M : SL(2, ZMod p)) {a : Fin 2 → ZMod p}, a ≠ 0 → M.1 *ᵥ a ≠ 0 := fun M a ha h => by
    have h' := congrArg (M⁻¹.1 *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, hmul, inv_mul_cancel, Matrix.mulVec_zero] at h'
    exact ha ((Matrix.one_mulVec a).symm.trans h')
  have hW : ∀ k (γ : SL(2, ℤ)) (M : SL(2, ZMod p)) a τ, w709496 k p (M.1 *ᵥ a) (γ • τ) =
      w709496 k p (((red γ)⁻¹ * M).1 *ᵥ a) τ := fun k γ M a τ => by
    rw [← w144036 k p γ _ τ, w418967, Matrix.mulVec_mulVec, hmul, mul_inv_cancel_left]
  have w181890 : ∀ (γ δ : SL(2, ℤ)) (M₁ M₂ : SL(2, ZMod p)) τ σ,
      R (M₂.1 * ψ * M₁⁻¹.1) (γ • τ) (δ • σ) =
        R (((red δ)⁻¹ * M₂).1 * ψ * ((red γ)⁻¹ * M₁)⁻¹.1) τ σ := fun γ δ M₁ M₂ τ σ => by
    rw [(hR.w635701 _ γ 1 τ _ (w557112 _ _)).2, ← (hR.w635701 _ 1 δ τ σ (w557112 _ _)).1, w418967,
      w418967, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, mul_inv_cancel_left, _root_.mul_inv_rev,
      inv_inv, ← hmul, ← Matrix.mul_assoc]
  have hω : ∀ (k : Fin 3) (a : Fin 2 → ZMod p), ∃ ω : ℕ → w012249 p, a ≠ 0 →
      w935909 p p (fun τ => w258430 k p * w709496 k p a τ) fun i => ω i := by
    intro k a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    · obtain ⟨ω, hω, h⟩ := w445303 k p a ha
      exact ⟨fun i => ⟨ω i, hω i⟩, fun _ => h⟩
  choose ω hω using hω
  have huniq : ∀ k a (β' : ℕ → w012249 p), a ≠ 0 →
      w935909 p p (fun τ => w258430 k p * w709496 k p a τ) (fun i => β' i) →
        β' = ω k a := fun k a β' ha h => funext fun i => Subtype.ext <| sub_eq_zero.1 <|
    ModularForm.w317353 hp0 (d := fun i => (β' i : ℂ) - ω k a i)
      (fun τ => by simpa only [sub_mul, sub_self] using (h.2 τ).sub ((hω k a ha).2 τ)) i
  have hj : ∀ {W : WeierstrassCurve F}, W.Δ ≠ 0 → ∀ P : w478571 F L W p ι ζ,
      ι (algebraMap F L (w420111 W)) = w949631 P.τ := fun {W} hΔ P => by
    obtain ⟨Λ₀, w833291, hτ, -⟩ := P.lattice
    rw [w432647 w513829 _ (by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ) Λ₀ w833291 P.τ hτ]
    simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hℓ : ∀ {j : F}, 0 < -w698702 v j →
      0 < (w191320 (F := F) w : ℝ) * (-w698702 v j : ℤ) / p := fun hj =>
    div_pos (mul_pos (Nat.cast_pos.2 (Ideal.ramificationIdx_pos _ _)) (Int.cast_pos.2 hj))
      (Nat.cast_pos.2 hp0)
  let V := Fin 3 × {a : Fin 2 → ZMod p // a ≠ 0}
  let Φ : red.range × red.range → Option (V ⊕ V) → ℍ → ℍ → ℂ := fun e a τ σ =>
    match a with
    | none => n * R (e.2.1.1 * ψ * e.1.1⁻¹.1) τ σ
    | some (.inl a) => w258430 a.1 p * w709496 a.1 p (e.1.1.1 *ᵥ a.2.1) τ
    | some (.inr a) => w258430 a.1 p * w709496 a.1 p (e.2.1.1 *ᵥ a.2.1) σ
  let s : red.range × red.range → Option (V ⊕ V) → ℕ × ℕ → w012249 p := fun e a q =>
    match a with
    | none => ∑ i, ∑ i', m (e.2.1.1 * ψ * e.1.1⁻¹.1) i i' * β i q.1 * β i' q.2
    | some (.inl a) => if q.2 = 0 then ω a.1 (e.1.1.1 *ᵥ a.2.1) q.1 else 0
    | some (.inr a) => if q.1 = 0 then ω a.1 (e.2.1.1 *ᵥ a.2.1) q.2 else 0
  let y : Option (V ⊕ V) → L := fun a =>
    match a with
    | none => n * ρ
    | some (.inl a) => w258430 a.1 p * w267276 P₁.e a.1 a.2.1
    | some (.inr a) => w258430 a.1 p * w267276 P₂.e a.1 a.2.1
  obtain ⟨Λ', w827815⟩ := w953423 ν w376242 hp0 ι hc (hj hΔ₁ P₁) (hj w214667 P₂) Φ
    (fun a => a.elim A (Sum.elim (fun _ => p) fun _ => 0))
    (fun a => a.elim A (Sum.elim (fun _ => 0) fun _ => p)) (fun e a q => κ (s e a q))
    (fun e a q => w053014 ν hκ _)
    (fun e a τ σ => by
      simp only [hκ]
      rcases a with _ | a | a
      · exact hR.w579199 (w557112 _ _) τ σ
      · simpa [s, Φ, apply_ite Subtype.val] using
          (w922872 ((hω a.1 _ (w713276 e.1.1 a.2.2)).2 τ) _).1
      · simpa [s, Φ, apply_ite Subtype.val] using
          (w922872 ((hω a.1 _ (w713276 e.2.1 a.2.2)).2 σ) _).2)
    (fun γ δ => ⟨Equiv.prodCongr (Equiv.mulLeft ⟨red γ, γ, rfl⟩⁻¹)
      (Equiv.mulLeft ⟨red δ, δ, rfl⟩⁻¹), fun e a τ σ => by
        rcases a with _ | a | a
        · exact congrArg (_ * ·) (w181890 γ δ _ _ τ σ)
        · exact congrArg (_ * ·) (hW _ γ _ _ τ)
        · exact congrArg (_ * ·) (hW _ δ _ _ σ)⟩)
    (e₀ := 1) (y := y) (fun a => by
      rcases a with _ | a | a
      · simp [y, Φ, hρ]
      · simp only [y, Φ, map_mul, map_natCast, w667558 hΔ₁ P₁ a.1 a.2.2]
        exact congrArg (_ * w709496 _ p · _) (Matrix.one_mulVec _).symm
      · simp only [y, Φ, map_mul, map_natCast, w667558 w214667 P₂ a.1 a.2.2]
        exact congrArg (_ * w709496 _ p · _) (Matrix.one_mulVec _).symm) (hℓ h₁.1) (hℓ h₂.1) Λ
  refine ⟨Λ', fun x₁ x₂ hx₁ hx₂ hj₁ hj₂ => ?_⟩
  obtain ⟨⟨⟨_, g₁, rfl⟩, ⟨_, g₂, rfl⟩⟩, D₀, hD⟩ := w827815 x₁ x₂ hx₁ hx₂ hj₁ hj₂
  refine ⟨g₁, g₂, fun k a β' ha hβ' => ⟨D₀, fun D w341762 => ?_⟩,
    fun k a β' ha hβ' => ⟨D₀, fun D w341762 => ?_⟩, D₀, fun D w341762 => ?_⟩
  · rw [huniq k _ β' (w713276 (red g₁) ha) hβ']
    convert hD (some (.inl (k, ⟨a, ha⟩))) D w341762 using 3
    · simp [y]
    · simp [w502595, w790884, Finset.sum_product, s, apply_ite κ, apply_ite (algebraMap L Ω)]
  · rw [huniq k _ β' (w713276 (red g₂) ha) hβ']
    convert hD (some (.inr (k, ⟨a, ha⟩))) D w341762 using 3
    · simp [y]
    · simp [w502595, w790884, Finset.sum_product_right, s, apply_ite κ,
        apply_ite (algebraMap L Ω)]
  · have h := hD none D w341762
    rw [w502595, w790884, Finset.sum_product] at h
    rw [w418967, w418967, hinv]
    exact h

end w387988
