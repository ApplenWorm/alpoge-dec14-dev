import P.M44538

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

namespace w778584

theorem w692352 {L : Type} [Field L] {O : ValuationSubring L} {k n₁ n₂ : ℕ} {A α : Fin n₁ → L} {B β : Fin n₂ → L}
    {γ γ' ν : L} (h0 : γ' ≠ 0) (e : O.valuation γ' = O.valuation γ) (hA : ∀ i, A i = γ ^ k * ν * α i)
    (hB : ∀ j, B j = ν * β j) (hα : (∀ i, α i ∈ O) ∧ ∃ i, O.valuation (α i) = 1)
    (hβ : (∀ j, β j ∈ O) ∧ ∃ j, O.valuation (β j) = 1) : w300071 O k A B γ' := by
  obtain ⟨m, i, hi⟩ := hα
  obtain ⟨m', j, hj⟩ := hβ
  refine ⟨h0, i, j, fun i' => ?_, fun j' => ?_, ?_⟩
  · rw [hA, hA, map_mul _ _ (α i), map_mul _ _ (α i'), hi]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m i')) _
  · rw [hB, hB, map_mul, map_mul, hj]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m' j')) _
  · rw [hA, hB, map_mul, map_mul, map_mul, map_pow, hi, hj, e, mul_assoc]

theorem w626910 {Y : Scheme.{0}} [IsIntegral Y] {z : Y} {O : ValuationSubring Y.functionField}
    (hO : O.toSubring = w461946 z) {f : Y.functionField} : w784698 z f ↔ O.valuation f = 1 := by
  have m : ∀ g, g ∈ w461946 z ↔ O.valuation g ≤ 1 := fun g => by rw [← hO, O.valuation_le_one_iff]; rfl
  rw [w784698, m, m, map_inv₀]
  refine ⟨fun h => h.2.1.antisymm ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2), fun h => ⟨?_, h.le, ?_⟩⟩
  · rintro rfl
    simp at h
  · rw [h, inv_one]

variable {Φ : w903946} {K : Type} [Field K] [CharZero K] (φ : Φ.w233111 K) {z : φ.C.X}
  {O : ValuationSubring φ.C.field} {d : Derivation K φ.C.field φ.C.field}

omit [CharZero K] in
theorem v243971 (hO : O.toSubring = w461946 z) {f : Φ.K} (hf : f ∈ w461946 (φ.i z)) :
    ∃ f', v230335 φ.q f f' ∧ f' ∈ O ∧ (O.valuation f' = 1 ↔ w784698 (φ.i z) f) := by
  obtain ⟨f', h1, h2, h3, -⟩ := (w519636.w513425 φ.C.X Φ.X φ.i).2 z f hf
  exact ⟨f', h1, show f' ∈ O.toSubring from hO ▸ h2, (w626910 hO).symm.trans h3⟩

omit [CharZero K] in
theorem w287147 (hO : O.toSubring = w461946 z) {n : ℕ} {s : Fin n → Φ.K} {u : Φ.K}
    (h : w012146 (φ.i z) s u) : ∃ α : Fin n → φ.C.field, (∀ i, v230335 φ.q (u * s i) (α i)) ∧ (∀ i, α i ∈ O) ∧
      ∃ i, O.valuation (α i) = 1 := by
  choose α h1 h2 h3 using fun i => v243971 φ hO (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨α, h1, h2, i, (h3 i).2 hi⟩

def w635257 (d : Derivation K φ.C.field φ.C.field) (l : φ.C.field) : Prop := l ≠ 0 ∧
  (∀ f e f' e', Φ.v494048 (Φ.c (v586620 φ.q)) f e → v230335 φ.q f f' → v230335 φ.q e e' → d f' = e' * l) ∧ ∀ z : φ.C.X, ∃ κ ≠ 0,
    v230335 φ.q (Φ.c (φ.i z) / Φ.c (v586620 φ.q)) κ ∧ (∀ f ∈ w461946 z, ∃ e ∈ w461946 z, d f = e * (κ * l)) ∧
      ∃ f ∈ w461946 z, ∃ e, w784698 z e ∧ d f = e * (κ * l)

theorem w130503 (hd : d ≠ 0) : ∃ l, w635257 φ d l := by
  obtain ⟨ϑ, w370961⟩ := w519636.w924084 _ K φ
  have key : ∀ f e : φ.C.field, D K φ.C.field f = e • ϑ → d f = e * d.liftKaehlerDifferential ϑ := fun f e h => by
    rw [← d.liftKaehlerDifferential_comp_D, h, map_smul, smul_eq_mul]
  refine ⟨d.liftKaehlerDifferential ϑ, fun w702372 => hd ?_, fun f e f' e' h1 h2 h3 => key _ _ (w370961.2 f e f' e' h1 h2 h3),
    fun z => ?_⟩
  · obtain ⟨-, e, he⟩ := w519636.w878208 K φ.C
    obtain ⟨z, hz⟩ := e.surjective ⟨⊤, fun _ => trivial⟩
    obtain ⟨κ, -, -, h, -⟩ := w519636.w444717 _ K φ ϑ w370961 z
    ext f
    obtain ⟨e', -, h'⟩ := h f (by rw [← (he z).1, hz]; trivial)
    rw [key _ _ h', w702372, mul_zero, Derivation.zero_apply]
  · obtain ⟨κ, w450000, hκ, h, f, hf, e, he, h'⟩ := w519636.w444717 _ K φ ϑ w370961 z
    refine ⟨κ, w450000, hκ, fun g hg => ?_, f, hf, e, he, by rw [key _ _ h', mul_assoc]⟩
    obtain ⟨e', m, h''⟩ := h g hg
    exact ⟨e', m, by rw [key _ _ h'', mul_assoc]⟩

omit [CharZero K] in
theorem v187697 (h : φ.i z ∉ Set.range Φ.z) : v586620 φ.q ∉ Set.range Φ.z := fun m => by
  rw [(w519636.w513425 φ.C.X Φ.X φ.i).1] at m
  exact h (((genericPoint_specializes z).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range m)

omit [CharZero K] in
theorem v929462 (x : φ.C.v294081) : φ.q ≫ Φ.π = spec (algebraMap K φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
  rw [Category.assoc, Category.assoc, φ.isPullback.w, ← Category.assoc, ← Category.assoc x.1, x.2, Category.id_comp,
    (w519636.w207791 K φ.C).1]

omit [CharZero K] in
theorem v629579 {l f₀ : φ.C.field} (hl : w635257 φ d l) (h₀ : v230335 φ.q (Φ.f (v586620 φ.q)) f₀) (n₀ : f₀ ≠ 0)
    {u₀ u f g s r : Φ.K} {α β f' a b : φ.C.field} (hα : v230335 φ.q (u₀ * s) α)
    (hβ : v230335 φ.q (u₀ * Φ.v222264 (v586620 φ.q) ^ Φ.k * r) β) (hg : D (Base Φ.π) Φ.K f = g • Φ.θ) (hf : v230335 φ.q f f')
    (ha : v230335 φ.q (u * s) a) (hb : v230335 φ.q (u * g ^ Φ.k * r) b) : (l / f₀) ^ Φ.k * α * b = d f' ^ Φ.k * a * β := by
  obtain ⟨e, m, he⟩ := (w519636.w859975 _ (v586620 φ.q)).2.2.2 f (v509008 hf)
  obtain ⟨e', w681963⟩ := ex m
  obtain rfl : g = e * Φ.c (v586620 φ.q) := smul_left_injective Φ.K Φ.ne (hg.symm.trans he)
  have n := ((v050325 h₀).1 n₀).1
  have key := v633342 (mul hα hb) (mul (pow (mul w681963 h₀) Φ.k) (mul ha hβ)) (by
    simp only [w945100.v222264, mul_pow, div_pow]
    field_simp)
  rw [hl.2.1 f e f' e' he hf w681963, mul_assoc, key]
  simp only [mul_pow, div_pow]
  field_simp

omit [CharZero K] in
theorem size (hO : O.toSubring = w461946 z) {l f₀ κ a γ : φ.C.field} (h₀ : v230335 φ.q (Φ.f (v586620 φ.q)) f₀)
    (n₀ : f₀ ≠ 0) (hκ : v230335 φ.q (Φ.c (φ.i z) / Φ.c (v586620 φ.q)) κ) (w450000 : κ ≠ 0) (ha : v230335 φ.q (Φ.f (φ.i z)) a)
    (a0 : a ≠ 0) {u₀ : Φ.K} {α₀ : Fin Φ.ν → φ.C.field} {β₀ : Fin Φ.ν' → φ.C.field}
    (hα₀ : ∀ i, v230335 φ.q (u₀ * Φ.s i) (α₀ i)) {i₀ : Fin Φ.ν} (hi₀ : α₀ i₀ ≠ 0)
    (hβ₀ : ∀ j, v230335 φ.q (u₀ * Φ.v222264 (v586620 φ.q) ^ Φ.k * Φ.r j) (β₀ j)) (w586492 : γ ≠ 0)
    (hγ : O.valuation γ = O.valuation (κ * l / a)) : w300071 O Φ.k (fun i => (l / f₀) ^ Φ.k * α₀ i) β₀ γ := by
  obtain ⟨u, hs, hr⟩ := Φ.presentation (φ.i z)
  obtain ⟨α, hα, mα⟩ := w287147 φ hO hs
  obtain ⟨β, hβ, w142726⟩ := w287147 φ hO hr
  have e₁ : ∀ i, α i * α₀ i₀ = α i₀ * α₀ i := fun i => v633342 (mul (hα i) (hα₀ i₀)) (mul (hα i₀) (hα₀ i)) (by ring)
  have n₁ := ((v050325 h₀).1 n₀).1
  have n₂ := ((v050325 ha).1 a0).1
  have n₃ := (w519636.w859975 Φ.tow919280 (v586620 φ.q)).1
  have e₂ : ∀ j, β j * α₀ i₀ * a ^ Φ.k = α i₀ * β₀ j * (κ * f₀) ^ Φ.k := fun j =>
    v633342 (mul (mul (hβ j) (hα₀ i₀)) (pow ha _)) (mul (mul (hα i₀) (hβ₀ j)) (pow (mul hκ h₀) _)) (by
      simp only [w945100.v222264, mul_pow, div_pow]
      field_simp)
  have n₄ : α i₀ ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := mα.2
    have := e₁ i
    rw [e, zero_mul, mul_eq_zero, or_iff_left hi₀] at this
    simp [this] at hi
  refine w692352 (ν := α₀ i₀ * a ^ Φ.k / (α i₀ * (κ * f₀) ^ Φ.k)) w586492 hγ (fun i => ?_) (fun j => ?_) mα w142726
  · rw [eq_div_of_mul_eq hi₀ (e₁ i)]
    simp only [mul_pow, div_pow]
    field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n₄ (pow_ne_zero _ (mul_ne_zero w450000 n₀)))]
    linear_combination (e₂ j).symm

theorem w399135 (Φ : w903946) (y : Φ.X) : ∃ g : Φ.K, w784698 y (g / Φ.f y) ∧
    (w784698 y g ∨ ∃ e e', Φ.v494048 (Φ.c y) g (e * e') ∧ w784698 y e ∧ w784698 y e') := by
  have E := w273237 w519636
  obtain ⟨ν, U, P, a, hU, h⟩ := w572503 w519636 E (w472446 w519636 (w096806 w519636) E)
    Φ.tow945100
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ j, U j from hU ▸ trivial)
  obtain ⟨-, le, h1, h2⟩ := h j
  refine ⟨_, h1 y hj, h2.imp (fun h => h y hj) fun h => ⟨_, _, ?_, h y hj, (P j).unit y (le hj)⟩⟩
  have := (P j).slope (a j)
  rw [w919280.v494048] at this ⊢
  rw [this, mul_assoc, div_mul_cancel₀ _ (w519636.w859975 Φ.tow919280 y).1]

end w778584
open w778584

theorem w638422 (_h : w601563) : w913029 := by
  intro Φ K _ _ φ x d hd hx
  obtain ⟨l, hl⟩ := w130503 φ hd
  obtain ⟨co, -, E⟩ := w273237 w519636 Φ.tow945100
  have gen := (w519636.w513425 φ.C.X Φ.X φ.i).1
  obtain ⟨f₀, h₀⟩ := ex (q := φ.q) (E _).1
  have n₀ := (v050325 h₀).2 ((E _).2.2 (v187697 φ hx))
  obtain ⟨u₀, hs, hr⟩ := Φ.presentation (v586620 φ.q)
  obtain ⟨α₀, hα₀, i₀, hi₀⟩ := v761929 hs
  obtain ⟨β₀, hβ₀, j₀, w095346⟩ := v761929 hr
  refine ⟨⟨φ.q, x.1 ≫ φ.i, fun i => (l / f₀) ^ Φ.k * α₀ i, β₀, v929462 φ x, gen ▸ (w519636.w766094 _ K φ).1 _, v187697 φ hx,
    Function.ne_iff.2 ⟨i₀, mul_ne_zero (pow_ne_zero _ (div_ne_zero hl.1 n₀)) hi₀⟩, Function.ne_iff.2 ⟨j₀, w095346⟩,
    fun u f g f' a b i j => v629579 φ hl h₀ n₀ (hα₀ i) (hβ₀ j)⟩, rfl, fun z O hO => ?_⟩
  have w958869 : ∀ f, f ∈ w461946 z ↔ f ∈ O := fun f => by rw [← hO]; rfl
  obtain ⟨κ, w450000, hκ, h₁, f, hf, e, he, h₂⟩ := hl.2.2 z
  obtain ⟨a, ha, w845128, w026888⟩ := v243971 φ hO (E (φ.i z)).1
  have sp : v586620 φ.q ⤳ φ.i z := gen ▸ (genericPoint_specializes z).map φ.i.continuous
  have w144888 : w784698 (v586620 φ.q) (Φ.f (φ.i z) / Φ.f (v586620 φ.q)) := ((co (φ.i z)).filter_mono sp).self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul ((v050325 (mul ha (v308409 h₀ n₀))).2 (div_eq_mul_inv (G := Φ.K) _ _ ▸ w144888))
  obtain ⟨g, hg, hg'⟩ := w399135 Φ (φ.i z)
  obtain ⟨w, hw, w383109, w585824⟩ := v243971 φ hO hg.2.1
  have w247127 := w585824.2 hg
  have w579066 : w ≠ 0 := fun e => by simp [e] at w247127
  have eg : g / Φ.f (φ.i z) * Φ.f (φ.i z) = g := div_mul_cancel₀ _ ((v050325 ha).1 a0).1
  have w806244 : v230335 φ.q g (w * a) := eg ▸ mul hw ha
  have w354588 : O.valuation (w * a) = O.valuation a := by rw [map_mul, w247127, one_mul]
  refine ⟨κ * l, w * a, mul_mem w383109 w845128, size φ hO h₀ n₀ hκ w450000 ha a0 hα₀ hi₀ hβ₀
    (div_ne_zero (mul_ne_zero w450000 hl.1) (mul_ne_zero w579066 a0)) (by rw [map_div₀, map_div₀, w354588]), fun f hf => ?_,
    ⟨f, (w958869 f).1 hf, by rw [h₂, map_mul, (w626910 hO).1 he, one_mul]⟩, fun lt => ?_, ?_⟩
  · obtain ⟨e, m, h⟩ := h₁ f ((w958869 f).2 hf)
    rw [h, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((w958869 e).1 m))
  · rcases hg' with u | ⟨e₁, e₂, s, u₁, w188269⟩
    · obtain ⟨g', v, -, w924294⟩ := v243971 φ hO u.2.1
      exact absurd (v633342 w806244 v rfl ▸ w924294.2 u) lt.ne
    · obtain ⟨ε₁, v₁, -, x₁⟩ := v243971 φ hO u₁.2.1
      obtain ⟨ε₂, v₂, -, x₂⟩ := v243971 φ hO w188269.2.1
      rw [hl.2.1 g _ _ _ ?_ w806244 (mul (mul v₁ v₂) hκ), mul_assoc, map_mul, map_mul, x₁.2 u₁, x₂.2 w188269, one_mul, one_mul]
      rw [w919280.v494048] at s ⊢
      rw [s, mul_assoc (e₁ * e₂), div_mul_cancel₀ _ (w519636.w859975 Φ.tow919280 _).1]
  · rw [w354588, ((O.valuation_le_one_iff _).2 w845128).lt_iff_ne, Ne, w026888, (E _).2, not_not]

end w439130.v240138.w478512
