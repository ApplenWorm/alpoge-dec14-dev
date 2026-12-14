import P.M21329
import P.M62924
import P.M09782
import P.M50162

noncomputable section
namespace w439130.V.w121505
open w439130.v875870 w439130.v875870.w961165 w439130.V.w052580 w667230

namespace w953514

private theorem w750311 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ∈ O) (hc0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hc
  calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1

private theorem w201656 {K : Type} [Field K] {κ φ c J : K} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (h : κ⁻¹ * φ = c * J) : c ≠ 0 ∧ κ / φ * J = c⁻¹ := by
  have w277847 : c * J ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hκ) hφ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul w277847
  refine ⟨hc0, ?_⟩
  have hφ' : φ = κ * (c * J) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hφ']
  field_simp [right_ne_zero_of_mul w277847]

private theorem w049252 {k : Type} [Field k] {V : w667230 k} {D : V.v211053}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.w660656 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem w268920 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Fin n → K)
    (e : Fin n → Derivation ℚ K K) (x : K) : (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem w605739 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (w107538 : Module.Basis (Fin n) K (Derivation ℚ K K)) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K} (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l : Fin n) :
    w296222 (fun j => w107538 j) y l = d l := by
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => w107538.repr (d l) j
  have hsum : ∀ l, d l = ∑ j, C l j • w107538 j := fun l => (w107538.sum_repr (d l)).symm
  have w624850 : C * Matrix.of (fun a i => w107538 a (y i)) = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hd i l
    rw [hsum l, w268920] at h
    simp only [Matrix.of_apply]
    rw [h]
    by_cases w425870 : i = l
    · subst w425870; simp
    · simp [w425870, Ne.symm w425870]
  have hinv : (Matrix.of fun a i => w107538 a (y i))⁻¹ = C := Matrix.inv_eq_left_inv w624850
  unfold w296222
  rw [hinv, hsum l]

private theorem w985162 {S S' K : Type} [CommRing S] [CommRing S'] [Field K] [Algebra S K]
    [Algebra S' K] {n : ℕ} {δ : Fin n → Derivation S K K} {δ' : Fin n → Derivation S' K K}
    (h : ∀ l x, δ l x = δ' l x) (L : List (Fin n)) (x : K) :
    w761390 δ L x = w761390 δ' L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change δ a (w761390 δ L x) = δ' a (w761390 δ' L x)
    rw [ih, h]

private theorem w564911 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K)
    (u : Fin n → K) : w693344 δ u = v511422 δ u / ∏ i, u i := by
  rw [← w603737, ← Matrix.det_transpose]
  rfl

private theorem w196662 (hC : w478902) {k : Type} [Field k] [NumberField k]
    {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s) (O : ValuationSubring V.K)
    (hO : ∀ c : ℚ, (c : V.K) ∈ O) : ∃ i, w032380 O (𝒜.t i) := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    w032380.w733639 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, hO, fun j => hx _ ((𝒜.w817967 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

private theorem w657277 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}
    (𝒜 : V.v420879 q s) {i : Fin (q + 1)} {A : V.v211053} {m : ℕ} {f σ : V.K}
    (hf : A.w660656 (𝒜.U i) f) (hσ : A.w884518 m σ) (O : ValuationSubring V.K)
    (hO : w032380 O (𝒜.t i)) : σ * f ^ m ∈ O := by
  refine hO.w733639 (((𝒜.w817967 i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.w707000 x
  have hsplit : σ * f ^ m = σ * A.eqn x ^ m * (f / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (w461946 x).mul_mem (hσ x) ((w461946 x).pow_mem (hf x hx).2.1 m)

end w953514

open w953514 in
theorem w598358 : w953514 := by
  intro hC w205450 hFE hCF hDF k _ _ V q s 𝒜 w107538 w197245
  refine ⟨w196662 hC 𝒜, fun i hU => ⟨fun K φ κ hK hκ => ?_,
    fun A m f σ hf hσ O hO => w657277 𝒜 hf hσ O hO⟩⟩
  have w336326 : κ ≠ 0 := w049252 hU hκ
  have w018247 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  refine ⟨fun O hO => ?_, fun D h hD hh => ?_⟩
  · obtain ⟨I, c, w515693, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • v633096 𝒜.τ) κ O hU
      (𝒜.w817967 i) hK hκ hO
    have w365541 : κ⁻¹ * φ = c * v511422 (fun j => w107538 j) (𝒜.t i ∘ I) :=
      w564123 hFE (w205450 k V) w107538 w197245 hc
    obtain ⟨hc0, heq⟩ := w201656 w336326 w018247 w365541
    refine ⟨I, ?_⟩
    rw [show v511422 w107538 (𝒜.t i ∘ I) = v511422 (fun j => w107538 j) (𝒜.t i ∘ I) from rfl, heq]
    exact w750311 O w515693 hc0
  · intro O hO
    obtain ⟨I, d, u, hd, ⟨c, w515693, hc⟩, hu, w573381⟩ :=
      hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • v633096 𝒜.τ) κ h O hU (𝒜.w817967 i) hK hκ hD hh hO
    let y : Fin V.dim → V.K := 𝒜.t i ∘ I
    let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
    have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
    have w365541 : κ⁻¹ * φ = c * v511422 (fun j => w107538 j) y :=
      w564123 hFE (w205450 k V) w107538 w197245 hc
    obtain ⟨hc0, w956409⟩ := w201656 w336326 w018247 w365541
    have w080892 : v511422 d' u = v511422 (fun j => w107538 j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
      w824334 w197245 d' u
    have hjm : v511422 (fun j => w107538 j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
      w505526 w197245 d' hd'
    have w083319 : v511422 d' u = v511422 d u := rfl
    rw [w083319] at w080892
    have key : κ / φ * h * w693344 (fun j => w107538 j) u = (h * v511422 d u / ∏ a, u a) * c⁻¹ := by
      rw [w564911, ← w956409]
      linear_combination (-(κ / φ * h * v511422 (fun j => w107538 j) u / ∏ a, u a)) * hjm +
        (-(h / (∏ a, u a) * (κ / φ * v511422 (fun j => w107538 j) y))) * w080892
    refine ⟨u, fun a => ?_, ?_⟩
    · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
      · exact Or.inl ⟨l, hl.symm⟩
      · refine Or.inr ⟨I, L, hlen, ?_⟩
        rw [hl]
        exact w985162 (fun l x => by rw [w605739 w107538 d' hd' l]; rfl) L h
    · rw [show w693344 w107538 u = w693344 (fun j => w107538 j) u from rfl, key, map_mul]
      exact one_le_mul w573381 (w750311 O w515693 hc0)

end w439130.V.w121505
