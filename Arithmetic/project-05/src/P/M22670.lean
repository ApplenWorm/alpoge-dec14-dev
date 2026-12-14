module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w641749

section Gauss

variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) {a b : M}

theorem w589352 (hb : v810589 O b) (q : ℚ) : (q : M) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := hb (C q) (by simpa using hq)
    rw [aeval_C, eq_ratCast] at h
    exact (O.valuation_le_one_iff _).1 h.le

theorem w770048 (hb : v810589 O b) : b ∈ O :=
  (O.valuation_le_one_iff _).1 (by simpa using (hb X X_ne_zero).le)

omit [CharZero M] in
theorem w977984 {u : M} (hu : O.valuation u = 1) : u⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])

omit [CharZero M] in
variable {O} in
theorem w497019 {x y : M} (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)) hx

def w317029 (hb : v810589 O b) (D : Derivation ℚ M M) : Subalgebra ℚ M where
  carrier := {r | r ∈ O ∧ D r ∈ O}
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  algebraMap_mem' q := by
    refine ⟨?_, ?_⟩
    · simpa using w589352 O hb q
    · rw [Derivation.map_algebraMap]
      exact zero_mem O

theorem w729564 (T : Subalgebra ℚ M) (ha : a ∈ T) (hb : b ∈ T) (P : ℚ[X][X]) :
    aevalAeval b a P ∈ T := by
  have h : (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M) = T.val.comp (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩) := by
    apply (aevalAevalEquiv ℚ M).symm.injective
    simp [aevalAevalEquiv_symm_apply]
  rw [h]
  exact (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩ P).2

variable {O}

theorem w354250 (ha : O.valuation a < 1) (hb : v810589 O b) (D : Derivation ℚ M M) (w838079 : D a ∈ O)
    (w826361 : D b ∈ O) (P : ℚ[X][X]) : aevalAeval b a P = 0 ∨ ∃ (t : ℕ) (u : M),
      O.valuation u = 1 ∧ D u ∈ O ∧ aevalAeval b a P = a ^ t * u := by
  have w278159 : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hT : ∀ Q : ℚ[X][X], aevalAeval b a Q ∈ w317029 O hb D :=
    w729564 _ (show a ∈ w317029 O hb D from ⟨w278159, w838079⟩)
      (show b ∈ w317029 O hb D from ⟨w770048 O hb, w826361⟩)
  induction P using Polynomial.recOnHorner with
  | M0 => exact Or.inl (map_zero _)
  | MC p c hp0 hc _ =>
    refine Or.inr ⟨0, _, ?_, (hT _).2, by rw [pow_zero, one_mul]⟩
    have hX : p = X * divX p := by simpa [hp0] using (X_mul_divX_add p).symm
    have hlt : O.valuation (aevalAeval b a p) < 1 := by
      rw [hX, map_mul]
      simpa using w497019 ha (hT (divX p)).1
    rw [map_add, aevalAeval_C, Valuation.map_add_eq_of_lt_right]
    · exact hb c hc
    · rwa [hb c hc]
  | MX p _ ih =>
    rcases ih with h | ⟨t, u, hu, w575570, h⟩
    · exact Or.inl (by rw [map_mul, h, zero_mul])
    · exact Or.inr ⟨t + 1, u, hu, w575570, by rw [map_mul, h]; simp; ring⟩

theorem w633729 (D : Derivation ℚ M M) (ha0 : a ≠ 0) (t : ℕ) {u : M} (hu : u ≠ 0) :
    D (a ^ t * u) / (a ^ t * u) = t * (D a / a) + D u / u := by
  have w462571 : ∀ n : ℕ, D (a ^ n) = n * a ^ n * (D a / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      field_simp
      push_cast
      ring
  rw [Derivation.leibniz, w462571, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w319369 (ha : O.valuation a < 1) (ha0 : a ≠ 0) (hb : v810589 O b) (D : Derivation ℚ M M)
    (w838079 : D a / a ∈ O) (w826361 : D b ∈ O) : ∀ g ∈ ℚ⟮a, b⟯, D g / g ∈ O := by
  have w278159 : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have w130341 : D a ∈ O := by simpa [ha0] using mul_mem w838079 w278159
  have w724196 : ∀ r ∈ Algebra.adjoin ℚ {a, b}, r = 0 ∨ D r / r ∈ O := by
    intro r hr
    obtain ⟨P, rfl⟩ : ∃ P : ℚ[X][X], aevalAeval b a P = r := by
      have hle : Algebra.adjoin ℚ {a, b} ≤ (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M).range := by
        rw [Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        exacts [⟨X, by simp⟩, ⟨C X, by simp⟩]
      exact hle hr
    rcases w354250 ha hb D w130341 w826361 P with h | ⟨t, u, hu, w575570, h⟩
    · exact Or.inl h
    · right
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      rw [h, w633729 D ha0 t hu0, div_eq_mul_inv (D u)]
      exact add_mem (mul_mem (natCast_mem O t) w838079) (mul_mem w575570 (w977984 O hu))
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  rcases eq_or_ne s 0 with hs0 | hs0
  · simp [hs0]
  have h1 := (w724196 r hr).resolve_left hr0
  have h2 := (w724196 s hs).resolve_left hs0
  have hq : D (r / s) / (r / s) = D r / r - D s / s := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [hq]
  exact sub_mem h1 h2

end Gauss

section Jacobian

variable {M : Type} [Field M] [CharZero M] {a b : M}

theorem w069473 (D : Derivation ℚ M M) (w838079 : D a = 0) (w826361 : D b = 0) :
    ∀ g ∈ ℚ⟮a, b⟯, D g = 0 := by
  have w724196 : ∀ r ∈ Algebra.adjoin ℚ {a, b}, D r = 0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [w838079, w826361]
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rw [Derivation.leibniz_div, w724196 r hr, w724196 s hs]
  simp

theorem w181630 (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) (D : Derivation ℚ M M)
    (w838079 : D a = 0) (w826361 : D b = 0) (w : M) : D w = 0 := by
  have hint := (halg w).isIntegral
  have hsep : (minpoly ℚ⟮a, b⟯ w).Separable := (minpoly.irreducible hint).separable
  have h0 : (D.compAlgebraMap ℚ⟮a, b⟯).mapCoeffs (minpoly ℚ⟮a, b⟯ w) = 0 := by
    ext i
    simp [w069473 D w838079 w826361 _ (coeff (minpoly ℚ⟮a, b⟯ w) i).2]
  have h := D.apply_aeval_eq w (minpoly ℚ⟮a, b⟯ w)
  rw [minpoly.aeval, map_zero, h0] at h
  simp only [map_zero, zero_add, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval _ w))

theorem w258796 (P : w209440 M) (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) : P.v511422 a b ≠ 0 := by
  intro w513829
  unfold w209440.v511422 at w513829
  obtain ⟨h1x, w443835, w951793, w869344⟩ := P.dual
  have hE := w181630 halg (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; linear_combination w513829)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
  have hb1 : P.D₁ b = 0 := by simpa [w443835, w869344] using hE P.y
  have hb2 : P.D₂ b = 0 := by simpa [h1x, w951793] using hE P.x
  have hF := w181630 halg (P.D₂ a • P.D₁ - P.D₁ a • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
    (by simp [hb1, hb2])
  have w350689 : P.D₁ a = 0 := by simpa [w443835, w869344] using hF P.y
  have h := w181630 halg P.D₁ w350689 hb1 P.x
  rw [h1x] at h
  exact one_ne_zero h

def w128643 (P : w209440 M) (a b : M) : Derivation ℚ M M :=
  (a / P.v511422 a b) • (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)

def w970677 (P : w209440 M) (a b : M) : Derivation ℚ M M :=
  (P.v511422 a b)⁻¹ • (P.D₁ a • P.D₂ - P.D₂ a • P.D₁)

theorem w130745 (P : w209440 M) (w : M) :
    w128643 P a b w = a / P.v511422 a b * (P.D₂ b * P.D₁ w - P.D₁ b * P.D₂ w) := by
  simp [w128643]

theorem w079491 (P : w209440 M) (w : M) :
    w970677 P a b w = (P.v511422 a b)⁻¹ * (P.D₁ a * P.D₂ w - P.D₂ a * P.D₁ w) := by
  simp [w970677]

theorem w175844 (P : w209440 M) (ha : a ≠ 0) (w513829 : P.v511422 a b ≠ 0) (s t : M) :
    P.v511422 s t / (s * t) = P.v511422 a b / a * (w128643 P a b s / s * (w970677 P a b t / t) -
      w970677 P a b s / s * (w128643 P a b t / t)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [w130745, w130745, w079491, w079491]
  unfold w209440.v511422 at w513829 ⊢
  field_simp
  ring

end Jacobian

theorem w095961 {K : Type} [Field K] [CharZero K] {π z : K}
    (h : ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w) (w : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ w := by
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ K := ⟨h⟩
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ (AlgebraicClosure K) := .trans ℚ⟮π, z⟯ K _
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have w428092 : ℚ⟮π, z⟯.map φ =
      ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ := by
    rw [adjoin_map, Set.image_pair]
    rfl
  rw [← w428092]
  obtain ⟨p, hp0, w683248⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮π, z⟯) w
  let e := equivMap ℚ⟮π, z⟯ φ
  refine ⟨p.map (e : ℚ⟮π, z⟯ →+* ℚ⟮π, z⟯.map φ), (Polynomial.map_ne_zero_iff e.injective).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at w683248
  convert w683248 using 2
  ext c
  simp [e, φ, IsScalarTower.algebraMap_apply ℚ⟮π, z⟯ K (AlgebraicClosure K)]

end w641749

open w641749 in
theorem w482464 : w641749 := by
  intro hLog w922230 w583871 K _ _ P O hfin w157548
  obtain ⟨hO, z, hz⟩ := w157548
  obtain ⟨π, w452736, w237831, w254537, halg⟩ := w583871 K P O z hfin hO hz
  obtain ⟨P', O', hx, hy, hcomap, hD⟩ := w922230 K P O
  have hle : ∀ w, O'.valuation (algebraMap K _ w) ≤ 1 ↔ O.valuation w ≤ 1 := by
    intro w
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hcomap]
    rfl
  have hequiv : (O'.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv O.valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {w} => hle w
  have hlt : ∀ w, O'.valuation (algebraMap K _ w) < 1 ↔ O.valuation w < 1 := fun w =>
    Valuation.isEquiv_iff_val_lt_one.1 hequiv
  have heq : ∀ w, O'.valuation (algebraMap K _ w) = 1 ↔ O.valuation w = 1 := fun w =>
    Valuation.isEquiv_iff_val_eq_one.1 hequiv
  have w559697 : v810589 O' (algebraMap K (AlgebraicClosure K) z) := fun p hp => by
    rw [aeval_algebraMap_apply, heq]
    exact hz p hp
  have w064382 : O'.valuation (algebraMap K (AlgebraicClosure K) π) < 1 := (hlt π).2 w237831
  have w877250 : algebraMap K (AlgebraicClosure K) π ≠ 0 := (_root_.map_ne_zero _).2 w452736
  have w067769 := w095961 halg
  have w083319 : ∀ u v, P'.v511422 (algebraMap K _ u) (algebraMap K _ v) = algebraMap K _ (P.v511422 u v) := by
    intro u v
    simp only [w209440.v511422, (hD _).1, (hD _).2, map_sub, map_mul]
  have hJ' := w258796 P' w067769
  have w513829 : P.v511422 π z ≠ 0 := fun h => hJ' (by rw [w083319, h, map_zero])
  refine ⟨π, (O.valuation_le_one_iff _).1 w237831.le, z, w770048 O hz, P', O', hx, hy, hcomap, ?_⟩
  rintro φ ⟨n, c, u, v, hc, hφ⟩
  set a := algebraMap K (AlgebraicClosure K) π with ha
  set b := algebraMap K (AlgebraicClosure K) z with hb
  have hA : ∀ g ∈ ℚ⟮a, b⟯, w128643 P' a b g / g ∈ O' := by
    refine w319369 w064382 w877250 w559697 _ ?_ ?_
    · rw [w130745, show P'.D₂ b * P'.D₁ a - P'.D₁ b * P'.D₂ a = P'.v511422 a b by
        unfold w209440.v511422; ring, div_mul_cancel₀ _ hJ', div_self w877250]
      exact one_mem O'
    · rw [w130745, show P'.D₂ b * P'.D₁ b - P'.D₁ b * P'.D₂ b = 0 by ring, mul_zero]
      exact zero_mem O'
  have hB : ∀ g ∈ ℚ⟮a, b⟯, w970677 P' a b g / g ∈ O' := by
    refine w319369 w064382 w877250 w559697 _ ?_ ?_
    · rw [w079491, show P'.D₁ a * P'.D₂ a - P'.D₂ a * P'.D₁ a = 0 by ring, mul_zero,
        zero_div]
      exact zero_mem O'
    · rw [w079491, show P'.D₁ a * P'.D₂ b - P'.D₂ a * P'.D₁ b = P'.v511422 a b by rfl,
        inv_mul_cancel₀ hJ']
      exact one_mem O'
  have h1 : ∀ s, w128643 P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (w589352 O' w559697) hA s (w067769 s)
  have h2 : ∀ s, w970677 P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (w589352 O' w559697) hB s (w067769 s)
  set m := ∑ i, c i * (w128643 P' a b (u i) / u i * (w970677 P' a b (v i) / v i) -
    w970677 P' a b (u i) / u i * (w128643 P' a b (v i) / v i)) with hm
  have w584886 : algebraMap K _ φ = P'.v511422 a b / a * m := by
    rw [hφ, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w175844 P' w877250 hJ']
    ring
  have w495259 : O'.valuation m < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ =>
    w497019 (hc i) (sub_mem (mul_mem (h1 _) (h2 _)) (mul_mem (h2 _) (h1 _)))
  have hm' : algebraMap K _ (φ * π / P.v511422 π z) = m := by
    rw [map_div₀, map_mul, ← w083319, ← ha, ← hb, w584886]
    field_simp
  have w740289 : O.valuation (φ * π / P.v511422 π z) < 1 := (hlt _).1 (hm' ▸ w495259)
  have hc' := w254537 _ w740289
  refine ⟨φ / P.v511422 π z, ?_, (div_mul_cancel₀ φ w513829).symm⟩
  rwa [show φ * π / P.v511422 π z / π = φ / P.v511422 π z by field_simp] at hc'

end w439130.v648205.w308999
