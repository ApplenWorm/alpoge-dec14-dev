module
public import P.M83298

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v131027.w950587
open Module w351061 Filter w439130.V.w564828.v786994

section Algebra
variable {K : Type} [Field K] [CharZero K]

theorem w933468 {ι : Type} [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K) :
    w563317 f g (v + h) = w563317 f g v + w563317 f g h := by
  simp only [w563317, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

theorem w227809 {ι : Type} [Fintype ι] (f g : ι → K) (a : K) (v : Derivation ℚ K K) :
    w563317 f g (a • v) = a * w563317 f g v := by
  simp only [w563317, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w959428 {ι : Type} [Fintype ι] (f g : ι → K) (v : Derivation ℚ K K) :
    w563317 f g (-v) = -w563317 f g v := by
  simp only [w563317, Derivation.neg_apply, neg_div, mul_neg, Finset.sum_neg_distrib]

theorem w800737 {ι ι' κ : Type} [Fintype ι] [Fintype ι'] {f g : ι → K} {f' g' : ι' → K}
    {b : κ → Derivation ℚ K K} (h : ∀ x, w563317 f g (b x) = w563317 f' g' (b x)) {v : Derivation ℚ K K}
    (w573381 : v ∈ Submodule.span K (Set.range b)) : w563317 f g v = w563317 f' g' v := by
  induction w573381 using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h y
  | zero => simp [w563317]
  | add x y _ _ hx hy => rw [w933468, w933468, hx, hy]
  | smul a x _ hx => rw [w227809, w227809, hx]

theorem w669071 {n : ℕ} (f γ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0) (v : Derivation ℚ K K) :
    w563317 f γ v = γ l * w563317 f (fun k => γ k / γ l) v := by
  simp only [w563317, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by field_simp

theorem w800270 (bracket : w476389) {n : ℕ} (f γ e φ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0)
    (he : ∀ k (D : Derivation ℚ K K), D (γ k / γ l) = e k * (D (φ k) / φ k)) (x y : Derivation ℚ K K)
    (hx : w563317 f γ x = 0) (hy : w563317 f γ y = 0) :
    w563317 f γ ⁅x, y⁆ = ∑ k, γ l * e k * (x (f k) / f k * (y (φ k) / φ k) - x (φ k) / φ k * (y (f k) / f k)) := by
  have hx' : w563317 f (fun k => γ k / γ l) x = 0 := by
    rw [w669071 f γ hl] at hx; exact (mul_eq_zero.1 hx).resolve_left hl
  have hy' : w563317 f (fun k => γ k / γ l) y = 0 := by
    rw [w669071 f γ hl] at hy; exact (mul_eq_zero.1 hy).resolve_left hl
  rw [w669071 f γ hl, bracket K (Fin n) f _ x y hx' hy', w893584, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [he k y, he k x]; ring

def w179055 {n : ℕ} (g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then 0 else if χ k = 1 then g k else 1 + g k

def w315724 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then f k else if χ k = 1 then g k else 1 + g k

theorem w327282 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n)
    (h0 : χ k = 0 → g k = 0) (h1 : χ k = 1 → g k ≠ 0) (h2 : χ k ≠ 0 → χ k ≠ 1 → 1 + g k ≠ 0)
    (D : Derivation ℚ K K) : D (g k) = w179055 g χ k * (D (w315724 f g χ k) / w315724 f g χ k) := by
  unfold w179055 w315724
  by_cases c0 : χ k = 0
  · simp [c0, h0 c0]
  by_cases c1 : χ k = 1
  · simp only [if_neg c0, if_pos c1]; field_simp [h1 c1]
  · simp only [if_neg c0, if_neg c1]
    have h := h2 c0 c1
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp

theorem w285252 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) :
    (χ k = 0 → w179055 g χ k = 0 ∧ w315724 f g χ k = f k) ∧
    (χ k = 1 → w179055 g χ k = g k ∧ w315724 f g χ k = g k) ∧
    (χ k = 2 → w179055 g χ k = 1 + g k ∧ w315724 f g χ k = 1 + g k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp +decide [w179055, w315724, h]

end Algebra

section w175802

theorem w908022 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) :
    0 ≤ v542752 w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem w404738 {w : AbsoluteValue ℚ ℝ} (hw : IsNonarchimedean w) {x : ℚ} (hx : w x < 1) :
    w (1 + x) = 1 := by
  have h1 : w (1 + x) ≤ 1 := (hw 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  have h2 : (1 : ℝ) ≤ max (w (1 + x)) (w (-x)) := by
    have := hw (1 + x) (-x); rwa [add_neg_cancel_right, map_one] at this
  rw [map_neg_eq_map] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact le_antisymm h1 h
  · exact absurd h (not_le.2 hx)

theorem w314856 {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (w : AbsoluteValue ℚ ℝ)
    (N : ℝ) (hN : ∀ (A : ι → κ ⊕ Unit → ℚ) (c : Unit → τ → ℚ) (l : τ → ι), 0 < v542752 w A →
      (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * v542752 w (fun α => A α ∘ .inl) ≤
        w542240 w N * v542752 w A)
    (A : ι → κ ⊕ Unit → ℚ) (γ : τ → ℚ) (l : τ → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < v542752 w A) (hρ : ρ ≠ 0)
    (hγ : ∀ k, w (γ k) ≤ w ρ) (w759598 : w ρ ≤ B) (w441061 : ∀ a, ∑ k, γ k * A (l k) (.inl a) = 0) :
    w (∑ k, γ k * A (l k) (.inr ())) * v542752 w (fun α => A α ∘ .inl) ≤ w542240 w N * B * v542752 w A := by
  have w409265 : 0 < w ρ := w.pos_iff.2 hρ
  have hsum : ∀ x, ∑ k, γ k / ρ * A (l k) x = (∑ k, γ k * A (l k) x) / ρ := fun x => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A (fun _ k => γ k / ρ) l hA
    (fun _ k => by rw [map_div₀, div_le_one w409265]; exact hγ k)
    (fun _ a => by rw [hsum, w441061 a, zero_div])
  rw [Matrix.det_unique, Matrix.of_apply, hsum, map_div₀] at h
  set S := w (∑ k, γ k * A (l k) (.inr ()))
  set V₁ := v542752 w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ := w908022 w _
  have hS : 0 ≤ S := w.nonneg _
  have hs : 0 ≤ w542240 w N := by
    by_contra hneg
    have h0 : 0 ≤ S / w ρ * V₁ := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hA]
  calc S * V₁ = w ρ * (S / w ρ * V₁) := by field_simp
    _ ≤ w ρ * (w542240 w N * v542752 w A) := mul_le_mul_of_nonneg_left h w409265.le
    _ ≤ B * (w542240 w N * v542752 w A) := mul_le_mul_of_nonneg_right w759598 (mul_nonneg hs hA.le)
    _ = w542240 w N * B * v542752 w A := by ring

theorem w768656 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {n : ℕ}
    (w : AbsoluteValue ℚ ℝ) (N : ℝ)
    (hN : ∀ (A : ι → κ ⊕ μ → ℚ) (c : Fin n ⊕ Fin n → ℚ) (l r : Fin n ⊕ Fin n → ι), 0 < v542752 w A →
      (∀ t, w (c t) ≤ 1) →
      (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
      w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        v542752 w (fun α => A α ∘ .inl) ^ 2 ≤ w542240 w N * v542752 w A ^ 2)
    (A : ι → κ ⊕ μ → ℚ) (C : Fin n → ℚ) (w384715 w144922 : Fin n → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < v542752 w A) (hρ : ρ ≠ 0)
    (hC : ∀ k, w (C k) ≤ w ρ) (w759598 : w ρ ≤ B)
    (w062432 : ∀ a x, ∑ k, (C k * A (w384715 k) (.inl a) * A (w144922 k) x - C k * A (w144922 k) (.inl a) * A (w384715 k) x) = 0 ∧
      ∑ k, (C k * A (w384715 k) x * A (w144922 k) (.inl a) - C k * A (w144922 k) x * A (w384715 k) (.inl a)) = 0) :
    w (Matrix.of fun a b => ∑ k, (C k * A (w384715 k) (.inr a) * A (w144922 k) (.inr b) -
        C k * A (w144922 k) (.inr a) * A (w384715 k) (.inr b))).det * v542752 w (fun α => A α ∘ .inl) ^ 2 ≤
      w542240 w N * B ^ Fintype.card μ * v542752 w A ^ 2 := by
  have w409265 : 0 < w ρ := w.pos_iff.2 hρ
  set c : Fin n ⊕ Fin n → ℚ := Sum.elim (fun k => C k / ρ) fun k => -(C k / ρ)
  set l : Fin n ⊕ Fin n → ι := Sum.elim w384715 w144922
  set r : Fin n ⊕ Fin n → ι := Sum.elim w144922 w384715
  have key : ∀ x y, ∑ t, c t * A (l t) x * A (r t) y =
      (∑ k, (C k * A (w384715 k) x * A (w144922 k) y - C k * A (w144922 k) x * A (w384715 k) y)) / ρ := fun x y => by
    simp only [c, l, r, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A c l r hA
    (fun t => by
      rcases t with k | k
      · simp only [c, Sum.elim_inl]; rw [map_div₀, div_le_one w409265]; exact hC k
      · simp only [c, Sum.elim_inr]; rw [map_neg_eq_map, map_div₀, div_le_one w409265]; exact hC k)
    (fun a x => ⟨by rw [key, (w062432 a x).1, zero_div], by rw [key, (w062432 a x).2, zero_div]⟩)
  set M := Matrix.of fun a b => ∑ k, (C k * A (w384715 k) (.inr a) * A (w144922 k) (.inr b) -
    C k * A (w144922 k) (.inr a) * A (w384715 k) (.inr b))
  have hM : (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)) = ρ⁻¹ • M := by
    ext a b; simp only [Matrix.of_apply, key, Matrix.smul_apply, smul_eq_mul, M]; ring
  rw [hM, Matrix.det_smul, map_mul, map_pow, map_inv₀] at h
  set S := w M.det
  set V₁ := v542752 w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ ^ 2 := sq_nonneg _
  have hS : 0 ≤ S := w.nonneg _
  have hp : 0 < w ρ ^ Fintype.card μ := pow_pos w409265 _
  have hs : 0 ≤ w542240 w N := by
    by_contra hneg
    have h0 : 0 ≤ (w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos hA 2)]
  calc S * V₁ ^ 2 = w ρ ^ Fintype.card μ * ((w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2) := by
        rw [inv_pow]; field_simp
    _ ≤ w ρ ^ Fintype.card μ * (w542240 w N * v542752 w A ^ 2) := mul_le_mul_of_nonneg_left h hp.le
    _ ≤ B ^ Fintype.card μ * (w542240 w N * v542752 w A ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w409265.le w759598 _) (mul_nonneg hs (pow_pos hA 2).le)
    _ = w542240 w N * B ^ Fintype.card μ * v542752 w A ^ 2 := by ring

end w175802

section Values
variable (𝒮 : w192698)

theorem w629212 (values : w189488) {τ : Type} [Fintype τ] (a b : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, a k * b k) = ∑ k, 𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Bool × τ)
    (fun p => if p.1 then a p.2 else b p.2) (∑ k, MvPolynomial.X (true, k) * MvPolynomial.X (false, k))
  simpa using h

theorem w206409 (values : w189488) {τ : Type} [Fintype τ] (a b c d e : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, (a k * b k * c k - a k * d k * e k)) =
      ∑ k, (𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) * 𝒮.𝔸.val i (c k) -
        𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (d k) * 𝒮.𝔸.val i (e k)) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Fin 5 × τ) (fun p => ![a, b, c, d, e] p.1 p.2)
    (∑ k, (MvPolynomial.X (0, k) * MvPolynomial.X (1, k) * MvPolynomial.X (2, k) -
      MvPolynomial.X (0, k) * MvPolynomial.X (3, k) * MvPolynomial.X (4, k)))
  simpa using h

theorem w013623 (X : w156643 𝒮) {κ : Type} (Φ : Finset X.K) (v : κ → Derivation ℚ X.K X.K) (i : ℕ)
    (w : Option Nat.Primes) {f : X.K} (hf : f ∈ Φ) (h : X.w806907 i w f) (a : κ) :
    w581994 X Φ (w380655 X v) i w ⟨f, hf⟩ a = 𝒮.𝔸.val i (X.ι (v a f / f)) := by
  unfold w581994; exact if_pos h

theorem w371523 (X : w156643 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (u : κ → Derivation ℚ X.K X.K) (i : ℕ) :
    (∑ᶠ w, Real.log (v542752 (v485645 w) (w581994 X Φ (w380655 X u) i w) ^ 2)) / 𝒮.J i =
      2 * (w927390 X Φ u i / 𝒮.J i) := by
  simp only [Real.log_pow, w927390]
  rw [← mul_finsum]; push_cast; ring

end Values

end w439130.V.w564828.v131027.w950587

namespace w439130.V.w564828.v131027
open Module w351061 Filter w439130.V.w564828.v786994 w950587

theorem w537470 : w864908 := by
  intro values w683356 w412403 w743221 w382262 w507665 bracket 𝒮 X Φ n r c r' f₀ g₀ b v t μ 𝒯 hΦ hb w573381 ht w477261
    hinv w441061 hlast w062432 w557112 w228200 w740289
  classical
  obtain ⟨hq, -, -, w713276, -, -, -, w552294⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨w618899, hnon, -⟩ := w683356
  have hb₁ : v810589 X fun x : Fin r ⊕ Fin c => b (.inl x) :=
    ⟨fun _ => hb.1 _, hb.2.comp Sum.inl Sum.inl_injective⟩
  have hu : v810589 X fun a : Fin r => b (.inl (.inl a)) :=
    ⟨fun _ => hb.1 _, hb.2.comp (fun a : Fin r => Sum.inl (Sum.inl a)) (Sum.inl_injective.comp Sum.inl_injective)⟩
  obtain ⟨hV, w522946⟩ := w412403 𝒮 X Φ _ b r' v hΦ hb w573381 w477261
  obtain ⟨hV₁, w989596⟩ := w412403 𝒮 X Φ _ (fun x : Fin r ⊕ Fin c => b (.inl x)) (r + c)
    (fun j => b (.inl (finSumFinEquiv.symm j))) hΦ hb₁
    ⟨fun _ => hb₁.1 _, hb₁.2.comp _ finSumFinEquiv.symm.injective⟩
    (congrArg (Submodule.span X.K) (finSumFinEquiv.symm.surjective.range_comp _).symm)
  obtain ⟨w846249, w102658⟩ := w412403 𝒮 X Φ _ (fun a : Fin r => b (.inl (.inl a))) r
    (fun a => b (.inl (.inl a))) hΦ hu hu rfl
  obtain ⟨N₁, hN₁⟩ := w382262 Φ (Fin r ⊕ Fin c) Unit (Fin n)
  obtain ⟨N₂, hN₂⟩ := w507665 Φ (Fin r) (Fin c) (Fin n ⊕ Fin n)
  have w763468 : ∀ p ∈ 𝒯, ∀ z ∈ Submodule.span X.K (Set.range b), w563317 p.1 p.2 z = w563317 f₀ g₀ z :=
    fun p hp _ hz => w800737 (w228200 p hp).1 hz
  have hmem : ∀ x y : Fin r ⊕ Fin c, ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
    hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
  have w878407 : ∀ p ∈ 𝒯, ∀ x, w563317 p.1 p.2 (b (.inl x)) = 0 := fun p hp x => ((w228200 p hp).1 _).trans (w441061 x)
  have w745081 : ∀ p ∈ 𝒯, ∀ z, ∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k) =
      t * X.ι (w563317 f₀ g₀ (b z)) := by
    intro p hp z
    rw [← (w228200 p hp).1 z, w563317, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  obtain ⟨C, hC⟩ : ∃ C : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → 𝒮.𝔸.L,
      C = fun p l χ k => t * X.ι (p.2 l * w179055 (fun k => p.2 k / p.2 l) χ k) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → X.K,
      φ = fun p l χ k => w315724 p.1 (fun k => p.2 k / p.2 l) χ k := ⟨_, rfl⟩
  have w969878 : ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3), p.2 l ≠ 0 →
      (∀ k, χ k = 0 → p.2 k / p.2 l = 0) → (∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0) →
      (∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0) → ∀ x y : Fin r ⊕ Fin c,
      ∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) * X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k)) =
        t * X.ι (w563317 f₀ g₀ ⁅b (.inl x), b (.inl y)⁆) := by
    intro p hp l χ hl h0 h1 h2 x y
    subst hC hφ
    rw [← w763468 p hp _ (hmem x y), w800270 bracket p.1 p.2 _ _ hl
      (fun k D => w327282 p.1 (fun k => p.2 k / p.2 l) χ k (h0 k) (h1 k) (h2 k) D) _ _
      (w878407 p hp x) (w878407 p hp y), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_sub]; ring
  obtain ⟨w878357, w807829⟩ : ∃ w878357 : Matrix (Fin c) (Fin c) 𝒮.𝔸.L,
      w878357 = Matrix.of fun a a' => t * X.ι (w563317 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := ⟨_, rfl⟩
  have hML : w878357.det =
      t ^ c * X.ι (Matrix.of fun a a' => w563317 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det := by
    have h : w878357 = t • X.ι.mapMatrix (Matrix.of fun a a' => w563317 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := by
      ext a a'; simp [w807829]
    rw [h, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
  have w465394 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (hq 0).mono fun i h => by simpa using h
  have w660188 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k, t * X.ι (p.2 k) ≠ 0 → 𝒮.𝔸.val i (t * X.ι (p.2 k)) ≠ 0 :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => by
      by_cases h0 : t * X.ι (p.2 k) = 0
      · exact Eventually.of_forall fun i h => (h h0).elim
      · exact (w713276 _ h0).mono fun i hi _ => hi
  have w783242 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ z, 𝒮.𝔸.val i (∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k)) =
      ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * 𝒮.𝔸.val i (X.ι (b z (p.1 k) / p.1 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun z => w629212 𝒮 values _ _
  have w113343 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) * X.ι (p.2 k / p.2 l)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) * 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_mul _ _
  have w000519 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l,
      𝒮.𝔸.val i (1 + X.ι (p.2 k / p.2 l)) = 1 + 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l =>
      (𝒮.𝔸.val_add 1 _).mp (𝒮.𝔸.val_one.mono fun i h1 h => by rw [h, h1])
  have w624075 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) + t * X.ι (p.2 k)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) + 𝒮.𝔸.val i (t * X.ι (p.2 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_add _ _
  have w327928 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3) (x y : Fin r ⊕ Fin c),
      𝒮.𝔸.val i (∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) *
          X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k))) =
      ∑ k, (𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (p.1 k) / p.1 k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (φ p l χ k) / φ p l χ k)) -
        𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (φ p l χ k) / φ p l χ k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (p.1 k) / p.1 k))) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun l => eventually_all.2 fun χ =>
      eventually_all.2 fun x => eventually_all.2 fun y => w206409 𝒮 values _ _ _ _ _
  have w234728 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i w878357.det = (w878357.map (𝒮.𝔸.val i)).det := w552294 (Fin c) w878357
  have w025473 : ∀ᶠ i in 𝒮.U, ∀ w,
      w440787 w (𝒮.𝔸.val i (t * X.ι (w563317 f₀ g₀ (b (.inr ()))))) *
          v542752 (v485645 w) (w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ≤
        w542240 (v485645 w) N₁ * bound 𝒮 μ i w ^ 1 * v542752 (v485645 w) (w581994 X Φ (w380655 X b) i w) ∧
      w440787 w (𝒮.𝔸.val i
          (t ^ c * X.ι (Matrix.of fun a a' => w563317 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)) *
          v542752 (v485645 w) (w581994 X Φ (w380655 X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2 ≤
        w542240 (v485645 w) N₂ * bound 𝒮 μ i w ^ c *
          v542752 (v485645 w) (w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2 := by
    filter_upwards [w740289, w465394, w660188, w783242, w113343, w000519, w624075, w327928, w234728, hV, hV₁] with
      i hs e0 w740670 w658565 w802052 w038248 w046127 w625968 w552267 w731994 w897097
    intro w
    obtain ⟨p, hp, w683248⟩ := hs w
    obtain ⟨k₀, hk₀⟩ : ∃ k, p.2 k ≠ 0 := by
      by_contra hcon; push_neg at hcon
      apply hlast; rw [← (w228200 p hp).1]; simp [w563317, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun k => v485645 w (𝒮.𝔸.val i (t * X.ι (p.2 k)))) ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, v485645 w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ v485645 w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      fun k => hl k (Finset.mem_univ _)
    have w083854 : 0 < v485645 w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      lt_of_lt_of_le ((v485645 w).pos_iff.2 (w740670 p hp k₀ (mul_ne_zero ht ((map_ne_zero _).2 hk₀)))) (hle k₀)
    have hρ : 𝒮.𝔸.val i (t * X.ι (p.2 l)) ≠ 0 := (v485645 w).pos_iff.1 w083854
    have w718564 : p.2 l ≠ 0 := by
      intro h0; apply hρ; rw [h0, map_zero, mul_zero, e0]
    have w759598 : v485645 w (𝒮.𝔸.val i (t * X.ι (p.2 l))) ≤ bound 𝒮 μ i w := by rw [w618899]; exact (w683248 l).2.2
    have hA : ∀ z, ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * w581994 X Φ (w380655 X b) i w ⟨p.1 k, (w683248 k).1⟩ z =
        𝒮.𝔸.val i (t * X.ι (w563317 f₀ g₀ (b z))) := fun z => by
      rw [← w745081 p hp z, w658565 p hp z]
      exact Finset.sum_congr rfl fun k _ => by simp only [w013623 𝒮 X Φ b i w (w683248 k).1 (w683248 k).2.1]
    refine ⟨?_, ?_⟩
    ·
      have h := w314856 (v485645 w) N₁ (hN₁ ℚ (v485645 w)) (w581994 X Φ (w380655 X b) i w)
        (fun k => 𝒮.𝔸.val i (t * X.ι (p.2 k))) (fun k => ⟨p.1 k, (w683248 k).1⟩) _ _ (w731994.1 w) hρ hle w759598
        (fun a => (hA (.inl a)).trans (by rw [w441061 a, map_zero, mul_zero, e0]))
      rw [hA, w618899] at h
      rw [pow_one]; exact h
    ·
      obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
          if p.2 k / p.2 l = 0 then 0 else if X.w806907 i w (p.2 k / p.2 l) then 1 else 2 := ⟨_, rfl⟩
      have w869464 : ∀ k, (χ k = 0 ∧ p.2 k / p.2 l = 0) ∨
          (χ k = 1 ∧ p.2 k / p.2 l ≠ 0 ∧ X.w806907 i w (p.2 k / p.2 l)) ∨
          (χ k = 2 ∧ p.2 k / p.2 l ≠ 0 ∧ ¬ X.w806907 i w (p.2 k / p.2 l)) := by
        intro k; subst hχ
        by_cases h0 : p.2 k / p.2 l = 0
        · exact Or.inl ⟨by simp only [if_pos h0], h0⟩
        · by_cases h1 : X.w806907 i w (p.2 k / p.2 l)
          · exact Or.inr (Or.inl ⟨by simp only [if_neg h0, if_pos h1], h0, h1⟩)
          · exact Or.inr (Or.inr ⟨by simp only [if_neg h0, if_neg h1], h0, h1⟩)
      have ex := fun k => w285252 p.1 (fun k => p.2 k / p.2 l) χ k
      have w839977 : ∀ k, C p l χ k = t * X.ι (p.2 l * w179055 (fun k => p.2 k / p.2 l) χ k) :=
        fun k => by rw [hC]
      have w157691 : ∀ k, φ p l χ k = w315724 p.1 (fun k => p.2 k / p.2 l) χ k := fun k => by rw [hφ]
      have w009678 : ∀ k, ¬ X.w806907 i w (p.2 k / p.2 l) →
          (∃ q, w = some q) ∧ 1 + p.2 k / p.2 l ∈ Φ ∧ X.w806907 i w (1 + p.2 k / p.2 l) ∧
            1 + p.2 k / p.2 l ≠ 0 := by
        intro k hna
        simp only [w156643.w806907, not_forall] at hna
        obtain ⟨q, hwq, _, hne1⟩ := hna
        subst hwq
        have hmul := w802052 p hp k l
        rw [mul_assoc, ← map_mul, mul_div_cancel₀ _ w718564] at hmul
        have hg1 : v485645 (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) ≤ 1 := by
          have h := hle k
          rw [hmul, map_mul] at h
          exact (mul_le_iff_le_one_right w083854).1 h
        have hlt : v485645 (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) < 1 :=
          lt_of_le_of_ne hg1 (by rw [w618899]; exact hne1)
        have h1 : v485645 (some q) (𝒮.𝔸.val i (X.ι (1 + p.2 k / p.2 l))) = 1 := by
          rw [map_add, map_one, w038248 p hp k l]; exact w404738 (hnon q) hlt
        have w183632 : 1 + p.2 k / p.2 l ≠ 0 := by
          intro h0; rw [h0, map_zero, e0, map_zero] at h1; exact zero_ne_one h1
        refine ⟨⟨q, rfl⟩, ((w228200 p hp).2 k l).2.resolve_left w183632, ?_, w183632⟩
        intro q' hq' _
        cases hq'
        rw [← w618899]; exact h1
      have h0 : ∀ k, χ k = 0 → p.2 k / p.2 l = 0 := fun k h => by
        rcases w869464 k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
        · exact absurd (h.symm.trans h') (by decide)
      have h1 : ∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0 := fun k h => by
        rcases w869464 k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
        · exact absurd (h.symm.trans h') (by decide)
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
      have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0 := fun k c0 c1 => by
        rcases w869464 k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, hg, hna⟩
        · exact absurd h' c0
        · exact absurd h' c1
        · exact (w009678 k hna).2.2.2
      have hφ' : ∀ k, φ p l χ k ∈ Φ ∧ X.w806907 i w (φ p l χ k) := by
        intro k; rw [w157691 k]
        rcases w869464 k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, hg, hna⟩
        · rw [((ex k).1 h).2]; exact ⟨(w683248 k).1, (w683248 k).2.1⟩
        · rw [((ex k).2.1 h).2]; exact ⟨((w228200 p hp).2 k l).1.resolve_left hg, ha⟩
        · rw [((ex k).2.2 h).2]; exact ⟨(w009678 k hna).2.1, (w009678 k hna).2.2.1⟩
      have w579527 : ∀ k, v485645 w (𝒮.𝔸.val i (C p l χ k)) ≤ v485645 w (𝒮.𝔸.val i (t * X.ι (p.2 l))) := by
        intro k; rw [w839977 k]
        rcases w869464 k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, hg, hna⟩
        · simp only [((ex k).1 h).1, mul_zero, map_zero, e0]; exact w083854.le
        · simp only [((ex k).2.1 h).1]; rw [mul_div_cancel₀ _ w718564]; exact hle k
        · obtain ⟨⟨q, hq⟩, -⟩ := w009678 k hna
          simp only [((ex k).2.2 h).1]
          rw [mul_add, mul_one, mul_div_cancel₀ _ w718564, map_add, mul_add, w046127 p hp k l]
          subst hq
          exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
      have hB : ∀ x y : Fin r ⊕ Fin c, ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (w683248 k).1⟩ x *
            w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ y -
          𝒮.𝔸.val i (C p l χ k) *
            w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ x *
            w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (w683248 k).1⟩ y) =
          𝒮.𝔸.val i (t * X.ι (w563317 f₀ g₀ ⁅b (.inl x), b (.inl y)⁆)) := fun x y => by
        rw [← w969878 p hp l χ w718564 h0 h1 h2 x y, w625968 p hp l χ x y]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [w013623 𝒮 X Φ _ i w (w683248 k).1 (w683248 k).2.1, w013623 𝒮 X Φ _ i w (hφ' k).1 (hφ' k).2]
      have h := w768656 (v485645 w) N₂ (hN₂ ℚ (v485645 w))
        (w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w)
        (fun k => 𝒮.𝔸.val i (C p l χ k)) (fun k => ⟨p.1 k, (w683248 k).1⟩) (fun k => ⟨φ p l χ k, (hφ' k).1⟩)
        _ _ (w897097.1 w) hρ w579527 w759598
        (fun a x => ⟨(hB (.inl a) x).trans (by rw [w062432 a x, map_zero, mul_zero, e0]),
          (hB x (.inl a)).trans (by rw [← lie_skew, w959428, w062432 a x, neg_zero, map_zero, mul_zero, e0])⟩)
      have w025206 : (Matrix.of fun a a' : Fin c => ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (w683248 k).1⟩ (.inr a) *
            w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a') -
          𝒮.𝔸.val i (C p l χ k) *
            w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a) *
            w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (w683248 k).1⟩ (.inr a'))).det =
          𝒮.𝔸.val i
            (t ^ c * X.ι (Matrix.of fun a a' => w563317 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det) := by
        rw [← hML, w552267]; congr 1; ext a a'
        rw [Matrix.of_apply, hB (.inr a) (.inr a'), w807829]; rfl
      rw [w025206, w618899, Fintype.card_fin] at h
      exact h
  have lin := w743221 𝒮
    (fun i w => v542752 (v485645 w) (w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w))
    (fun i w => v542752 (v485645 w) (w581994 X Φ (w380655 X b) i w)) _ _ μ N₁ 1
    (t * X.ι (w563317 f₀ g₀ (b (.inr ())))) (mul_ne_zero ht ((map_ne_zero _).2 hlast))
    (by
      filter_upwards [w025473, hV, hV₁] with i hL w573381 hv₁
      exact ⟨hv₁.2, w573381.2, fun w => ⟨hv₁.1 w, w573381.1 w, (hL w).1⟩⟩) w989596 w522946
  have w747341 := w743221 𝒮
    (fun i w => v542752 (v485645 w) (w581994 X Φ (w380655 X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2)
    (fun i w => v542752 (v485645 w) (w581994 X Φ (w380655 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2) _ _ μ N₂ c
    (t ^ c * X.ι (Matrix.of fun a a' => w563317 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)
    (mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero _).2 w557112))
    (by
      filter_upwards [w025473, hV₁, w846249] with i hL hv₁ hv₀
      refine ⟨hv₀.2.subset fun w hw => ?_, hv₁.2.subset fun w hw => ?_,
        fun w => ⟨pow_pos (hv₀.1 w) 2, pow_pos (hv₁.1 w) 2, (hL w).2⟩⟩
      all_goals (rw [Function.mem_support] at hw ⊢; rw [Real.log_pow] at hw; exact right_ne_zero_of_mul hw))
    ((w102658.const_mul 2).congr fun i => (w371523 𝒮 X Φ _ i).symm)
    ((w989596.const_mul 2).congr fun i => (w371523 𝒮 X Φ _ i).symm)
  push_cast at lin w747341
  linarith

end w439130.V.w564828.v131027
