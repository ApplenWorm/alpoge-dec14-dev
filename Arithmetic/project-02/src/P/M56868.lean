import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588
open scoped NNReal Classical Matrix

namespace w618290

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem w921474 {V : ValuationSubring K} (c : V) (w : W) : c • w = (c : K) • w := rfl

theorem w563119 {V : ValuationSubring K} (f : W →ₗ[K] W') {S : Set W} {T : Set W'}
    (h : ∀ y ∈ S, f y ∈ Submodule.span V T) {y : W} (hy : y ∈ Submodule.span V S) :
    f y ∈ Submodule.span V T := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [w921474, map_smul]; exact w738408 c.2 hy

theorem w332964 {V : ValuationSubring K} {α : Type} (d : α → W) {S S' : Set α} (hS : S ⊆ S')
    {a a' : K} (ha' : a' ≠ 0) (h : a / a' ∈ V) :
    Submodule.span V ((fun f => a • d f) '' S) ≤ Submodule.span V ((fun f => a' • d f) '' S') := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have e : a • d f = (a / a') • (a' • d f) := by rw [smul_smul, div_mul_cancel₀ _ ha']
  show a • d f ∈ _
  rw [e]
  exact w738408 h (Submodule.subset_span ⟨f, hS hf, rfl⟩)


section Maps

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r n : ℕ}

theorem w642625 (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

theorem w794261 {α : Type} (A : Finset α) (c : α → Ω) (q : α → Fin r → Ω) :
    up K (∑ i ∈ A, c i • q i) = ∑ i ∈ A, algebraMap Ω K (c i) • up K (q i) := by
  ext j
  · simp [up, Finset.sum_apply, Prod.fst_sum, map_sum, Algebra.smul_def]
  · simp [up, Prod.snd_sum]

def w063006 (π : Matrix (Fin n) (Fin r) Ω) : w467740 K r →ₗ[K] w467740 K n where
  toFun g := (π.map (algebraMap Ω K) *ᵥ g.1, g.2)
  map_add' g g' := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c g := by ext <;> simp [Matrix.mulVec_smul]

theorem w783142 (π : Matrix (Fin n) (Fin r) Ω) (g : w467740 K r) :
    w063006 π g = (π.map (algebraMap Ω K) *ᵥ g.1, g.2) := rfl

theorem w239569 (π : Matrix (Fin n) (Fin r) Ω) (e : Fin r → Ω) : w063006 π (up K e) = up K (π *ᵥ e) := by
  ext j
  · simp only [w783142, up]
    exact (RingHom.map_mulVec (algebraMap Ω K) π e j).symm
  · rfl

theorem w885300 (κ : Fin r → Ω) (g : w467740 K r) : (w687699 κ g).1 = (algebraMap Ω K ∘ κ) ⬝ᵥ g.1 := by
  simp [w687699, dotProduct, Algebra.smul_def]

theorem w011412 (π : Matrix (Fin n) (Fin r) Ω) {κ : Fin r → Ω} {κ' : Fin n → Ω} (h : κ' ᵥ* π = κ)
    (g : w467740 K r) : w687699 κ' (w063006 π g) = w687699 κ g := by
  ext
  · rw [w885300, w885300, w783142, Matrix.dotProduct_mulVec, ← h]
    congr 1
    ext l
    exact (RingHom.map_vecMul (algebraMap Ω K) π κ' l).symm
  · rfl

end Maps
section w267866

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

def v798554 (b : w267866 L t) : Ω := if 1 < b.1 t then t else 1

theorem w128778 (b : w267866 L t) : b.1 (v798554 b) = max 1 (b.1 t) := by
  unfold v798554
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · simp [max_eq_left (not_lt.1 h)]

theorem w519593 (ht : t ≠ 0) (b : w267866 L t) : v798554 b ≠ 0 := by
  unfold v798554
  split_ifs <;> simp [ht]

theorem w550260 (ht : t ≠ 0) (b : w267866 L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) :
    V.valuation (algebraMap Ω K (v798554 b)) = max 1 (V.valuation (algebraMap Ω K t)) := by
  rcases h with h | h
  · have h1 : V.valuation (algebraMap Ω K t) = 1 := by
      have hle := (V.valuation_le_one_iff _).2 (h t)
      have hinv := (V.valuation_le_one_iff _).2 (h t⁻¹)
      rw [map_inv₀, map_inv₀] at hinv
      have w713276 : V.valuation (algebraMap Ω K t) ≠ 0 := by simp [ht]
      exact le_antisymm hle ((inv_le_one₀ (zero_lt_iff.2 w713276)).1 hinv)
    unfold v798554
    split_ifs <;> simp [h1]
  · unfold v798554
    split_ifs with hb
    · have hn : algebraMap Ω K t ∉ V := fun m => (not_le.2 hb) ((h t).1 m)
      rw [← V.valuation_le_one_iff, not_le] at hn
      exact (max_eq_right hn.le).symm
    · have hm := (V.valuation_le_one_iff _).2 ((h t).2 (not_lt.1 hb))
      simp [max_eq_left hm]

theorem w848266 (hG : w737261) [IsAlgClosed K] (V : ValuationSubring K) {τ : K}
    (hτ : V.valuation τ = max 1 (V.valuation (algebraMap Ω K t))) : v893965 (v892529 K t) V τ := by
  refine ((hG K V).2.2.2 (Fin 2) ![1, algebraMap Ω K t] τ ?_).2 ?_
  · intro h
    simpa using congrFun h 0
  · rw [hτ]
    simp [Fin.univ_succ]

theorem w630352 (hG : w737261) [IsAlgClosed K] (V : ValuationSubring K) {D : v445937 K} {u τ : K}
    (hu : v893965 D V u) (hτ : v893965 (v892529 K t) V τ) (k : ℕ) : v893965 (D + (k : ℚ) • v892529 K t) V (u * τ ^ k) :=
  (((hG K V).2.1 D u hu).2.2.2 _ _ (((hG K V).2.2.1 _ τ k).1 hτ)).1

theorem w063421 (hG : w737261) [IsAlgClosed K] (V : ValuationSubring K) {D : v445937 K} {u : K}
    (hu : v893965 D V u) : u ≠ 0 := ((hG K V).2.1 D u hu).1

theorem w877763 (hG : w737261) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : v893965 (v500975 s) V u) (i : ι) : s i / u ∈ V := by
  rw [← v759039 V (w063421 hG V hu), ((hG K V).2.2.2 ι s u hs).1 hu]
  exact Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)

theorem w641752 (hG : w737261) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : v893965 (v500975 s) V u) : ∃ i, s i ≠ 0 ∧ u / s i ∈ V := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    (fun i => V.valuation (s i))
  have w573381 := ((hG K V).2.2.2 ι s u hs).1 hu
  rw [hi] at w573381
  have hsi : s i ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at w573381
    exact w063421 hG V hu w573381
  exact ⟨i, hsi, (v759039 V hsi).1 w573381.le⟩

theorem w504797 {ρ : ℕ} {ν : w267866 L t → (Fin ρ → Ω) → ℝ≥0} (h : w092911 ν (⊤ : Submodule Ω (Fin ρ → Ω)))
    (b : w267866 L t) (c : Ω) (v : Fin ρ → Ω) : ν b (c • v) = b.1 c * ν b v := by
  obtain ⟨r, e, he, w041700⟩ := h.1 b
  exact w041700.smul c (he ▸ Submodule.mem_top)

end w267866
section w875754

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem w005632 (hG : w737261) [IsAlgClosed K] (ht : t ≠ 0) (b : w267866 L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) (k : ℕ) :
    v893965 (v892529 K t) V (algebraMap Ω K (v798554 b)) ∧ (algebraMap Ω K (v798554 b) ^ k)⁻¹ ∈ V ∧
      algebraMap Ω K t ^ k / algebraMap Ω K (v798554 b) ^ k ∈ V ∧ algebraMap Ω K (v798554 b) ≠ 0 := by
  have w573381 := w550260 ht b V h
  have h0 : algebraMap Ω K (v798554 b) ≠ 0 := by simp [w519593 ht b]
  refine ⟨w848266 hG V w573381, ?_, ?_, h0⟩
  · rw [← V.valuation_le_one_iff, map_inv₀, map_pow, w573381]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  · rw [← div_pow]
    exact pow_mem ((v759039 V h0).1 (w573381 ▸ le_max_right _ _)) k

variable {ρ : ℕ} {ν : w267866 L t → (Fin ρ → Ω) → ℝ≥0}

theorem w573879 (h : w092911 ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : w267866 L t) {k : ℕ} {q : Fin ρ → Ω}
    (hq : ν b q ≤ max 1 (b.1 t) ^ k) : ν b ((v798554 b ^ k)⁻¹ • q) ≤ 1 := by
  have hpos : 0 < max 1 (b.1 t) ^ k := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) k
  rw [w504797 h, map_inv₀, map_pow, w128778]
  exact (inv_mul_le_iff₀ hpos).2 (by simpa using hq)

theorem w824894 (h : w092911 ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : w267866 L t) (k : ℕ) {e : Fin ρ → Ω}
    (he : ν b e ≤ 1) : ν b (v798554 b ^ k • e) ≤ max 1 (b.1 t) ^ k := by
  rw [w504797 h, map_pow, w128778]
  exact mul_le_of_le_one_right (by positivity) he

theorem w738800 (ht : t ≠ 0) (b : w267866 L t) (k : ℕ) (u : K) (q : Fin ρ → Ω) :
    (u * algebraMap Ω K (v798554 b) ^ k) • up K ((v798554 b ^ k)⁻¹ • q) = u • up K q := by
  have h0 : algebraMap Ω K (v798554 b) ^ k ≠ 0 := pow_ne_zero _ (by simp [w519593 ht b])
  rw [w642625, smul_smul, map_inv₀, map_pow, mul_assoc, mul_inv_cancel₀ h0, mul_one]

end w875754
section w738162

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {n : ℕ}

theorem w807793 {x : K} {A A' : Derivation ℤ K K} (hD : w053146 L t x A A') (c : L) :
    v231836 A A' (algebraMap Ω K (t - algebraMap L Ω c)) = ((algebraMap Ω K (t - algebraMap L Ω c))⁻¹, 0) := by
  have hA : A (algebraMap Ω K (t - algebraMap L Ω c)) = 1 := by
    rw [map_sub, A.map_sub, hD.w578634, show algebraMap Ω K (algebraMap L Ω c) = w220534 Ω c from rfl, hD.const,
      sub_zero]
  have hA' : A' (algebraMap Ω K (t - algebraMap L Ω c)) = 0 := hD.vert _
  ext
  · show A _ / _ = _
    rw [hA, one_div]
  · show A' _ / _ = 0
    rw [hA', zero_div]

theorem w587485 (κ' : Fin n → Ω) (a : K) (q : Fin n → Ω) :
    w687699 κ' (a • up K q) = (a * algebraMap Ω K (κ' ⬝ᵥ q), 0) := by
  ext
  · rw [w885300, Prod.smul_fst]
    show (algebraMap Ω K ∘ κ') ⬝ᵥ (a • (algebraMap Ω K ∘ q)) = _
    rw [dotProduct_smul, RingHom.map_dotProduct, smul_eq_mul]
  · simp [w687699, up]

theorem w421907 {x : K} {A A' : Derivation ℤ K K} (hD : w053146 L t x A A') (c : L)
    (h : t - algebraMap L Ω c ≠ 0) {p : Ω} (hp : p ≠ 0) (k : ℕ) (κ' : Fin n → Ω) {u : K} (hu : u ≠ 0)
    (a : K) (q : Fin n → Ω) : w687699 κ' (a • up K q) = ((a / u) * algebraMap Ω K
      (κ' ⬝ᵥ ((p ^ k)⁻¹ • q) * (t - algebraMap L Ω c))) •
        ((u * algebraMap Ω K p ^ k) • v231836 A A' (algebraMap Ω K (t - algebraMap L Ω c))) := by
  have hp' : algebraMap Ω K p ≠ 0 := by simpa using hp
  have h' : algebraMap Ω K (t - algebraMap L Ω c) ≠ 0 := (map_ne_zero _).2 h
  rw [w587485, w807793 hD c]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, dotProduct_smul, map_mul, map_inv₀, map_pow]
    field_simp
  · simp

end w738162
end w618290

open w618290 in
theorem w043266 : w467659 := by
  intro w537204 w265582 hG L Ω K _ _ _ _ _ t x hL hx A A' hD r n κ ν P G ι _ s w859874 w418122 hs w965514 π κ' ν' w437290 hle hκ w463900
  have := hx.closed
  have ht : t ≠ 0 := fun h => hL.trans (h ▸ isAlgebraic_zero)
  have htc : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c h =>
    hL.trans (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)
  obtain ⟨k₀, hk⟩ := w265582.w945019 L Ω t hL (Fin n → Ω) ν' ⊤ w437290
  obtain ⟨B, hB⟩ := hk k₀ le_rfl
  obtain ⟨Z, w512847⟩ := w463900
  obtain ⟨Ψ, hΨ⟩ := w965514.log
  have hU := fun V : ValuationSubring K => w265582.under L Ω t hL K V
  refine ⟨P.image (π *ᵥ ·), G.image (w063006 π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • w063006 π g) ∪
    (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1), k₀, w437290, ?_, w965514.flat, ?_⟩
  · intro b V hV
    obtain ⟨u, θ, y, hu, hθ, hy, hyV, p, w772245, ⟨c, p₀, hp₀, rfl⟩, w, w477261⟩ := w965514.shape b V hV
    obtain ⟨w423081, hinv, w256465, w551961⟩ := w005632 hG ht b V ((hU V).2 b hV) k₀
    have hu0 := w063421 hG V hu
    set τ := algebraMap Ω K (v798554 b) with hτ
    let ψ : w467740 K r →ₗ[K] w467740 K n := τ ^ k₀ • w063006 π
    have hψ : ∀ g, ψ g = τ ^ k₀ • w063006 π g := fun g => rfl
    set G' := G.image (w063006 π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • w063006 π g) ∪
      (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1) with hG'
    have hgen : ∀ g ∈ G, ψ g ∈ (G' : Set (w467740 K n)) := by
      intro g hg
      rw [hψ, hτ]
      unfold v798554
      split_ifs
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      · rw [map_one, one_pow, one_smul]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
    have w536946 : ∀ g ∈ Submodule.span V (G : Set (w467740 K r)), ψ g ∈ Submodule.span V (G' : Set (w467740 K n)) :=
      fun g hg => w563119 ψ (fun g hg => Submodule.subset_span (hgen g hg)) hg
    refine ⟨u * τ ^ k₀, θ, y, w630352 hG V hu w423081 k₀, hθ, hy, hyV, π *ᵥ (c • p₀), (hle b _).trans w772245,
      ⟨c, π *ᵥ p₀, Finset.mem_image_of_mem _ hp₀, Matrix.mulVec_smul π c p₀⟩,
      τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), ?_⟩
    have e1 : ∀ e, ψ (u • up K e) = (u * τ ^ k₀) • up K (π *ᵥ e) := fun e => by
      rw [hψ, map_smul, w239569, smul_smul, mul_comm]
    have e2 : ψ ((u / y) • up K (c • p₀)) = (u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)) := by
      rw [hψ, map_smul, w239569, smul_smul]
      congr 1
      ring
    have w694113 : ψ (w, u * θ * y) = (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y) := by
      rw [hψ, w783142]
      ext
      · rfl
      · simp only [Prod.smul_snd, smul_eq_mul]
        ring
    apply le_antisymm
    · rw [Submodule.span_le]
      have hT : ∀ g ∈ Submodule.span V (G : Set (w467740 K r)), ψ g ∈ Submodule.span V
          ((fun e => (u * τ ^ k₀) • up K e) '' {v | ν' b v ≤ 1} ∪
            {(u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)),
              (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y)}) := by
        intro g hg
        rw [w477261] at hg
        refine w563119 ψ ?_ hg
        rintro g (⟨e, he, rfl⟩ | hg)
        · rw [e1]
          exact Submodule.subset_span (Or.inl ⟨π *ᵥ e, (hle b e).trans he, rfl⟩)
        · rcases hg with rfl | rfl
          · rw [e2]
            exact Submodule.subset_span (Or.inr (Or.inl rfl))
          · rw [w694113]
            exact Submodule.subset_span (Or.inr (Or.inr rfl))
      intro g hg
      rw [hG', Finset.coe_union, Finset.coe_union] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : w063006 π g₀ = (τ ^ k₀)⁻¹ • ψ g₀ := by
          rw [hψ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ w551961), one_smul]
        rw [SetLike.mem_coe, e]
        exact w738408 hinv (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : algebraMap Ω K t ^ k₀ • w063006 π g₀ = (algebraMap Ω K t ^ k₀ / τ ^ k₀) • ψ g₀ := by
          rw [hψ, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ w551961)]
        rw [SetLike.mem_coe, e]
        exact w738408 w256465 (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have w713750 := (Finset.mem_product.1 hq).1
        have e : s i • up K q = (s i / u) • ((u * τ ^ k₀) • up K ((v798554 b ^ k₀)⁻¹ • q)) := by
          rw [w738800 ht b k₀ u q, smul_smul, div_mul_cancel₀ _ hu0]
        rw [SetLike.mem_coe, e]
        exact w738408 (w877763 hG V hs hu i) (Submodule.subset_span (Or.inl
          ⟨_, w573879 w437290 b ((hB b).1 q w713750).2, rfl⟩))
    · rw [Submodule.span_le]
      rintro g (⟨e, he, rfl⟩ | hg)
      · obtain ⟨i₀, hi₀, w407711⟩ := w641752 hG V hs hu
        obtain ⟨a, ha, hae⟩ := (hB b).2 (v798554 b ^ k₀ • e) Submodule.mem_top (w824894 w437290 b k₀ he)
        have hsum : (u * τ ^ k₀) • up K e =
            ∑ q ∈ B, algebraMap Ω K (a q) • ((u / s i₀) • (s i₀ • up K q)) := by
          simp_rw [smul_smul (u / s i₀), div_mul_cancel₀ _ hi₀, smul_comm _ u, ← Finset.smul_sum,
            ← w794261, ← hae, w642625, smul_smul, map_pow]
          rfl
        show (u * τ ^ k₀) • up K e ∈ _
        rw [hsum]
        refine Submodule.sum_mem _ fun q hq => w738408 (hV _ (ha q)) (w738408 w407711 ?_)
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(q, i₀), Finset.mem_product.2 ⟨hq, Finset.mem_univ _⟩, rfl⟩)))
      · rcases hg with rfl | rfl
        · rw [SetLike.mem_coe, ← e2]
          exact w536946 _ (w477261 ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [SetLike.mem_coe, ← w694113]
          exact w536946 _ (w477261 ▸ Submodule.subset_span (Or.inr (Or.inr rfl)))
  · refine ⟨Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)), ?_⟩
    intro V hV u' hu' g hg
    obtain ⟨b, hb⟩ := (hU V).1.1 hV
    obtain ⟨u, hu⟩ := (hG K V).1 (v500975 s)
    obtain ⟨w423081, hinv, w256465, w551961⟩ := w005632 hG ht b V ((hU V).2 b hb) k₀
    have hu0 := w063421 hG V hu
    have w343311 := w063421 hG V hu'
    set τ := algebraMap Ω K (v798554 b) with hτ
    have hgen := w630352 hG V hu w423081 k₀
    have w573381 : V.valuation u' = V.valuation (u * τ ^ k₀) := (((hG K V).2.1 _ _ hgen).2.2.1 u').1 hu'
    have w890153 : ∀ (a : K) (S : Set K), S ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) →
        a / (u * τ ^ k₀) ∈ V → Submodule.span V ((fun f => a • v231836 A A' f) '' S) ≤
          Submodule.span V ((fun f => u' • v231836 A A' f) ''
            ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)))) := by
      intro a S hS ha
      refine w332964 _ hS w343311 ?_
      have hm : u * τ ^ k₀ / u' ∈ V := (v759039 V w343311).1 w573381.ge
      have e : a / u' = a / (u * τ ^ k₀) * (u * τ ^ k₀ / u') := by
        field_simp
      rw [e]
      exact mul_mem ha hm
    have w198739 : (Ψ : Set K) ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
      rw [Finset.coe_union]
      exact Set.subset_union_left
    simp only [Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [w011412 π hκ]
      refine w890153 u _ w198739 ?_ (hΨ V hV u hu g₀ hg₀)
      rw [div_mul_cancel_left₀ hu0]
      exact hinv
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [← w584171, map_smul, w584171, w011412 π hκ]
      refine w890153 (algebraMap Ω K t ^ k₀ * u) _ w198739 ?_ ?_
      · rw [mul_comm (algebraMap Ω K t ^ k₀) u, mul_div_mul_left _ _ hu0]
        exact w256465
      · refine w563119 (algebraMap Ω K t ^ k₀ • (LinearMap.id : (K × K) →ₗ[K] K × K)) ?_
          (hΨ V hV u hu g₀ hg₀)
        rintro _ ⟨f, hf, rfl⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
    · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have w713750 := (Finset.mem_product.1 hq).1
      obtain ⟨c, w230147, hc⟩ := w512847 b
      have hm := hc _ (w573879 w437290 b ((hB b).1 q w713750).2)
      rw [w421907 hD c (htc c) (w519593 ht b) k₀ κ' hu0 (s i) q]
      refine w738408 (mul_mem (w877763 hG V hs hu i) (hb _ hm)) ?_
      refine w890153 (u * τ ^ k₀) {algebraMap Ω K (t - algebraMap L Ω c)} ?_ ?_ (Submodule.subset_span ⟨_, rfl, rfl⟩)
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ w230147)
      · rw [div_self (mul_ne_zero hu0 (pow_ne_zero _ w551961))]
        exact one_mem V

end w439130.w893729.v024315
