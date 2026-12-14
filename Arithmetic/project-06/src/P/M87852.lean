module
public import P.M69096
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry Module IsLocalRing w439130.V.w052580 w667230

namespace w286158

private theorem v621831 {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (Algebra.IsIntegral.isIntegral c).isAlgebraic
  obtain ⟨y, hy, hyc⟩ := hc.exists_integral_multiple
  have w573381 : O.valuation.Integers O :=
    { hom_inj := Subtype.coe_injective
      map_le_one := O.valuation_le_one
      exists_of_le_one := fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).mp h⟩, rfl⟩ }
  have h1 : IsIntegral O (algebraMap k K (y • c)) :=
    (hyc.map (IsScalarTower.toAlgHom ℤ k K)).tower_top
  have h2 : algebraMap k K (y • c) ∈ O :=
    (O.valuation_le_one_iff _).mp (w573381.isIntegral_iff_v_le_one.mp h1)
  have h3 : (((y : ℚ)⁻¹ : ℚ) : K) ∈ O := hO _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hy' : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy
  have : algebraMap k K c = (((y : ℚ)⁻¹ : ℚ) : K) * algebraMap k K (y • c) := by
    rw [zsmul_eq_mul, map_mul, map_intCast, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ hy', one_mul]
  rw [this]
  exact mul_mem h3 h2

private theorem w256660 {k K : Type} [Field k] [Field K] [Algebra k K] (O : ValuationSubring K)
    {s : ℕ} (t : Fin s → K) (hk : ∀ c : k, algebraMap k K c ∈ O) (ht : ∀ j, t j ∈ O) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range t)) : f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ht j
  | algebraMap c => exact hk c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end w286158

open w286158 in
theorem w288378 : w286158 := by
  intro w471497 w109318 w158503 k _ _ V U s t K ω κ O hU ht hK hκ hO
  obtain ⟨x, hxU, -, O', w716877, hdom⟩ := w471497 k V U O hU fun f hf =>
    w256660 O t (v621831 O hO.1) hO.2 ((ht f).mp hf)
  obtain ⟨I, -, hI⟩ := w109318 k V U s t x ht hxU
  have w525770 : ∀ j, w078076 x (t j) := fun j =>
    (ht (t j)).mpr (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun l => w525770 (I l)
  have w365541 : w303648 x (κ⁻¹ • ω) := by
    rw [hK.2]
    have h := (hκ x hxU).2.2
    rwa [inv_div, div_eq_mul_inv, mul_comm] at h
  obtain ⟨T, c, z, hc, hz, hω⟩ := w365541
  choose c' hc' using hc
  choose z' hz' using hz
  obtain ⟨σ, hσ⟩ := w158503 k V.K (V.X.presheaf.stalk x) V.dim y (fun a => by
      obtain ⟨e, he, hD⟩ := hI (algebraMap _ V.K a) ⟨a, rfl⟩
      choose e' w681963 using he
      exact ⟨e', by simp only [w681963, hy, hD]⟩) T c' z'
  refine ⟨I, algebraMap _ V.K σ, w716877 (hdom.1 σ), ?_⟩
  rw [hω]
  simpa only [v633096, hc', hz', hy, Function.comp_def] using hσ

end w439130.v875870
