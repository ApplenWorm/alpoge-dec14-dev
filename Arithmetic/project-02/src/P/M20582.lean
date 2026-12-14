import P.M21824

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open w285463 w285463.v861911 w285463.v296206

namespace w919802

theorem w692352 {L : Type} [Field L] {n n' k : ℕ} {A a : Fin n → L} {B b : Fin n' → L} {γ : L} {U : ValuationSubring L}
    (h0 : γ ≠ 0) (e : ∀ i j, A i * b j = γ ^ k * a i * B j) (ha : ∀ i, a i ∈ U) (hb : ∀ j, b j ∈ U) {i₀ j₀}
    (u : U.valuation (a i₀) = 1) (u' : U.valuation (b j₀) = 1) : w300071 U k A B γ := by
  have v : ∀ i j, U.valuation (A i) * U.valuation (b j) = U.valuation γ ^ k * U.valuation (B j) * U.valuation (a i) :=
    fun i j => by rw [← map_mul, e, map_mul, map_mul, map_pow, mul_right_comm]
  have w : U.valuation (A i₀) = U.valuation γ ^ k * U.valuation (B j₀) := by simpa [u, u'] using v i₀ j₀
  refine ⟨h0, i₀, j₀, fun i => ?_, fun j => ?_, w⟩
  · have := v i j₀
    rw [u', mul_one, ← w] at this
    rw [this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (ha i))
  · have := v i₀ j
    rw [u, mul_one, w, mul_assoc, mul_right_inj' (pow_ne_zero _ (by simpa using h0))] at this
    rw [← this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (hb j))

end w919802
open w919802

theorem w839729 (_h : w029876) : v893965 := by
  classical
  intro K L _ _ _ _ Φ d S
  obtain ⟨f₀, m₀, e₀, s₀, u₀⟩ := v500581 S
  obtain ⟨t, ht⟩ := ex m₀
  have co := (w727006 Φ.tow945100).2.1
  have ne := w248437 co
  have : ∀ y, ∃ w, v586620 S.q ⤳ y → w ≠ 0 ∧ v230335 S.q (e₀ * (Φ.v222264 y / Φ.v222264 (v586620 S.q))⁻¹) w := fun y => by
    by_cases h : v586620 S.q ⤳ y
    · have u := v231634 u₀ (w457840 (v215511 co h))
      obtain ⟨w, hw⟩ := ex u.2.1
      exact ⟨w, fun _ => ⟨(v050325 hw).2 u, hw⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose w hw using this
  refine ⟨fun y => d t / w y, fun y h => ?_⟩
  obtain ⟨u, ⟨fs, i₀, us⟩, fr, j₀, w036286⟩ := Φ.presentation y
  choose a ha using fun i => ex (le h (fs i))
  choose b hb using fun j => ex (le h (fr j))
  have a0 := (v050325 (ha i₀)).2 (w841299 h us)
  have w277002 := (v050325 (hb j₀)).2 (w841299 h w036286)
  have key : ∀ f e f' e', Φ.v494048 (Φ.v222264 y) f e → v230335 S.q f f' → v230335 S.q e e' → ∀ i j,
      S.A i * (e' ^ Φ.k * b j) = d f' ^ Φ.k * a i * S.B j := fun f e f' e' s v v' i j => by
    refine S.cross u f (e * Φ.v222264 y) f' _ _ i j s v (ha i) ?_
    convert mul (pow v' Φ.k) (hb j) using 1
    ring
  have k₀ := key f₀ _ t _ (s₀.trans (by rw [inv_div, mul_assoc, div_mul_cancel₀ _ (ne y)])) ht (hw y h).2
  have w579066 := (hw y h).1
  have k₁ : ∀ i j, S.A i * b j = (d t / w y) ^ Φ.k * a i * S.B j := fun i j => by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← k₀, eq_div_iff (pow_ne_zero _ w579066)]
    ring
  have w586492 : d t / w y ≠ 0 := fun z => S.w369831 (funext fun i => by
    have := k₁ i j₀
    rw [z, zero_pow Φ.pos.ne', zero_mul, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right w277002)
  have t0 : d t ≠ 0 := fun z => w586492 (by rw [z, zero_div])
  refine ⟨w586492, fun z h' => ?_, fun f e f' e' s v v' => ?_, insert (u * Φ.s i₀)⁻¹ (insert (u * Φ.v222264 y ^ Φ.k * Φ.r j₀)⁻¹
    (Finset.univ.image (fun i => u * Φ.s i) ∪ Finset.univ.image fun j => u * Φ.v222264 y ^ Φ.k * Φ.r j)),
    ?_, fun U m => ?_⟩
  · have := (hw z h').1
    have := u₀.1
    have := ne y
    have := ne z
    have := ne (v586620 S.q)
    convert mul (hw z h').2 (v308409 (hw y h).2 w579066) using 1 <;> field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 S.w253090
    refine mul_right_cancel₀ a0 (mul_right_cancel₀ hj ?_)
    rw [← key f e f' e' s v v', mul_left_comm, k₁, mul_pow]
    ring
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro _ (rfl | rfl | ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩)
    exacts [us.2.2, w036286.2.2, fs i, fr j]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at m
    have w845128 := fun i => v049065 (m _ (.inr (.inr (.inl ⟨i, Finset.mem_univ _, rfl⟩)))) (ha i)
    have w841755 := fun j => v049065 (m _ (.inr (.inr (.inr ⟨j, Finset.mem_univ _, rfl⟩)))) (hb j)
    exact w692352 w586492 k₁ w845128 w841755 (v511997 a0 (w845128 _) (v049065 (m _ (.inl rfl)) (v308409 (ha _) a0)))
      (v511997 w277002 (w841755 _) (v049065 (m _ (.inr (.inl rfl))) (v308409 (hb _) w277002)))

end w439130.v240138.w478512
