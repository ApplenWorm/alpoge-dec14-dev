module
public import P.M30898
public import P.M09782

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w276642
open AlgebraicGeometry IsLocalRing w439130.V.w052580 w667230

variable {k : Type} [Field k] {V : w667230 k}

theorem w037525 {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) : ∃ x ∈ U.1, ∃ f ∈ w943580 Y x, f ≠ 0 := by
  obtain ⟨U', hU'⟩ : ∃ U' : V.X.affineOpens, Y.ideal U' ≠ ⊥ := by
    by_contra! H
    exact hY (Scheme.IdealSheafData.ext (funext H))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
  obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
    fun hb => ha0 ((basicOpen_eq_bot_iff a).1 hb)
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, w859447, hyU⟩ := nonempty_preirreducible_inter U'.1.isOpen U.1.isOpen
    ⟨z, V.X.basicOpen_le a hz⟩ ⟨x, hx⟩
  have : Nonempty U'.1 := ⟨⟨y, w859447⟩⟩
  refine ⟨y, hyU, _, ⟨U', w859447, a, ha, rfl⟩, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField V.X w859447 a]
  exact fun h0 => ha0 (Scheme.germToFunctionField_injective V.X U'.1 (h0.trans (map_zero _).symm))

theorem w312946 {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) {n : ℕ} {h : Fin n → V.K} (hh : w085055 Y U h) : ∃ i, h i ≠ 0 := by
  obtain ⟨x, hx, f, hf, w029106⟩ := w037525 hY hU
  obtain ⟨c, -, rfl⟩ := (hh x hx f).1 hf
  by_contra! H
  simp [H] at w029106

theorem w465244 {W : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X}
    (hx : x ∈ U.1) {n : ℕ} {j : Fin n → V.K} (hj : w085055 W U j) (l : Fin n) : j l ∈ w943580 W x := by
  refine (hj x hx (j l)).2 ⟨fun i => if i = l then 1 else 0, fun i => ?_, by simp [ite_mul]⟩
  dsimp only
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

theorem w060163 {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X} (hx : x ∈ U.1)
    {n : ℕ} {h : Fin n → V.K} (hh : w085055 Y U h) {O : ValuationSubring V.K}
    (hO : ∀ f, w078076 x f → f ∈ O) {i₀ : Fin n} (hi₀ : ∀ i, O.valuation (h i) ≤ O.valuation (h i₀))
    {f : V.K} (hf : f ∈ w943580 Y x) : O.valuation f ≤ O.valuation (h i₀) := by
  obtain ⟨c, hc, rfl⟩ := (hh x hx f).1 hf
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _ (hc i)))).trans (hi₀ i)

theorem w550039 {K : Type} [Field K] [CharZero K] {m : ℕ} (d : Fin m → Derivation ℚ K K) (u : Fin m → K) :
    (Matrix.of fun a b => d b (u a) / u a).det = (∏ a, u a)⁻¹ * v511422 d u := by
  rw [← Finset.prod_inv_distrib, v511422, ← Matrix.det_mul_column]
  congr 1
  ext a b
  simp [div_eq_inv_mul]

end w439130.v875870.w604267.w276642

namespace w439130.v875870.w604267
open AlgebraicGeometry IsLocalRing w439130.V.w052580 w667230 w276642

theorem w087972 : w276642 := by
  intro w491196 w205450 hFE w634891 k _ _ V U s n t τ w107538 K φ κ Y W c h j hU ht w197245 hK hκ hM hY hW
  obtain ⟨w597482, w547309, w098827⟩ := hM
  obtain ⟨i', hi'⟩ := w312946 w597482 hU hY
  refine ⟨⟨i', hi'⟩, w312946 w547309 hU hW, fun l hl O hO w791811 => ?_⟩
  have w034648 : w556954 k V.dim O := w634891 k V.K V.dim O hO
  let S : Subalgebra k V.K := { O.toSubring with algebraMap_mem' := w034648.1 }
  have hreg : ∀ f, (∀ x ∈ U.1, w078076 x f) → f ∈ O := fun f hf =>
    Algebra.adjoin_le (S := S) (by rintro _ ⟨i, rfl⟩; exact w791811.2 i) ((ht f).1 hf)
  obtain ⟨x, hxU, hdom⟩ := w491196 k V U O hU hreg
  have w180757 : ∀ f, w078076 x f → f ∈ O := by
    rintro f ⟨a, rfl⟩
    exact hdom.1 a
  have w336326 : κ ≠ 0 := fun h0 => (hκ x hxU).1 (by simp [h0])
  have w018247 : φ ≠ 0 := fun h0 => hK.1 (by simp [h0])
  have hη : w303648 x (κ⁻¹ • φ • v633096 τ) := by
    rw [hK.2 x κ⁻¹]
    have := (hκ x hxU).2.2
    rwa [inv_div, div_eq_inv_mul] at this
  obtain ⟨u, g, f, w834811, w029106, w239573, w964395⟩ :=
    w098827 x O w034648 w180757 hdom.2 _ hη (j l) (w465244 hxU hW l)
  have w083319 := w961165.w564123 hFE (w205450 k V) w107538 w197245 w239573
  have w003901 : κ⁻¹ * φ = g * (Matrix.of fun a b => w107538 b (u a) / u a).det := by
    rw [w083319, w550039]
    ring
  set D := (Matrix.of fun a b => w107538 b (u a) / u a).det
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [w336326, w018247] at w003901
  have : Nonempty (Fin n) := ⟨i'⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (h i)
  refine ⟨u, i₀, ?_⟩
  have w313712 : κ / (φ * j l) * D * (j l * g) = 1 := by
    calc κ / (φ * j l) * D * (j l * g) = κ * (g * D) / φ := by field_simp
      _ = 1 := by rw [← w003901]; field_simp
  have w036682 : (κ / (φ * j l)) ^ c.den * h i₀ ^ c.num * D ^ c.den * (j l * g) ^ c.den = h i₀ ^ c.num := by
    calc _ = (κ / (φ * j l) * D * (j l * g)) ^ c.den * h i₀ ^ c.num := by ring
      _ = h i₀ ^ c.num := by rw [w313712, one_pow, one_mul]
  have hA : O.valuation ((j l * g) ^ c.den) ≠ 0 := by simp [hl, hg0]
  have w858944 : O.valuation ((j l * g) ^ c.den) ≤ O.valuation (h i₀ ^ c.num) := by
    have hsplit : (j l * g) ^ c.den = ((j l * g) ^ c.den / f ^ c.num) * f ^ c.num := by
      field_simp
    rw [hsplit, map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 w964395)).trans ?_
    rw [map_pow, map_pow]
    exact pow_le_pow_left' (w060163 hxU hY w180757 hi₀ w834811) _
  rw [← w036682, map_mul] at w858944
  have := mul_le_mul_left w858944 (O.valuation ((j l * g) ^ c.den))⁻¹
  rwa [mul_assoc, mul_inv_cancel₀ hA, mul_one] at this

end w439130.v875870.w604267
