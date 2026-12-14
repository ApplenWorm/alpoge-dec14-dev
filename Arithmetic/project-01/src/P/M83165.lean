import P.M20782
import P.M49350

set_option autoImplicit false

noncomputable section

open MvPolynomial w341306

namespace w675311

theorem w537991 : w566127 → w145366 → w236131 := by
  intro k w530770 s N n d a b L _ _ O F w702938 hprim f
  classical
  obtain ⟨G, hFG, hG⟩ := w530770 s N n d a b L _ w702938
  obtain ⟨⟨e, -, he⟩, w512932⟩ := k.w553143 s N d
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have hmul : w294144 d F := by
    have h := w702938.w248965
    unfold w294144 at h ⊢
    rwa [support_map_of_injective _ hinj] at h
  have w428092 : ∀ β, map O.subtype (w553143 d F β) = w553143 d (map O.subtype F) β := fun β => by
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [coeff_map, he, he, coeff_map]
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      refine ⟨?_, (w512932 O F hmul).1 β⟩
      rw [w428092]
      exact (k.sat N L _).1 (Ideal.subset_span ⟨β, rfl⟩)
    | zero => exact ⟨by rw [map_zero]; exact Ideal.zero_mem _, isHomogeneous_zero _ _ _⟩
    | add x y _ _ hx hy => exact ⟨by rw [map_add]; exact Ideal.add_mem _ hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx =>
      rw [smul_eq_C_mul]
      exact ⟨by rw [map_mul]; exact Ideal.mul_mem_left _ _ hx.1, hx.2.C_mul c⟩
  · rintro ⟨hf, hfd⟩
    have w779249 : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
    obtain ⟨-, -, -, -, h5, w911673, -⟩ := k.w258717 s N d L G w779249
    have w713276 : w258717 G ≠ 0 := hFG ▸ w702938.ne
    have hli : ∀ u : Fin (s + 1) → L, ∑ j, u j • G j = 0 → u = 0 := fun u hu => by
      funext j
      have h1 := w911673 (Matrix.updateRow 1 j u)
      have h2 := w911673 (Matrix.updateRow 1 j 0)
      have h3 : (fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j u j' i • G i) =
          fun j' => ∑ i, Matrix.updateRow (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) L) j 0 j' i • G i := by
        funext j'
        by_cases hj : j' = j
        · subst hj
          simp [hu]
        · simp only [Matrix.updateRow_ne hj]
      rw [h3, h2, w881619.w626045, w881619.w626045] at h1
      exact (C_injective _ _ (mul_right_cancel₀ w713276 h1)).symm
    have hfin : (Set.range fun α : Fin (s + 1) → Fin N →₀ ℕ =>
        (Matrix.of fun j l => (G j).coeff (α l)).det).Finite := by
      refine (w881619.w052614 (w258717 G)).subset ?_
      rintro _ ⟨α, rfl⟩
      exact h5 α
    obtain ⟨α, G₀, w660186, w354342⟩ := w881619.w730648 O G hli hfin
    have hd' : ∀ l, (w910061 O.subtype G₀ l).IsHomogeneous d := fun l => ((hG _).1 (w660186 l)).2
    have hd₀ : ∀ l, (G₀ l).IsHomogeneous d := fun l => IsHomogeneous.of_map hinj (hd' l)
    obtain ⟨-, -, -, w969539, -, -, w002667, -⟩ := k.w258717 s N d O G₀ hd₀
    obtain ⟨-, -, -, -, -, w393090, -⟩ := k.w258717 s N d L _ hd'
    obtain ⟨γ₀, w730233⟩ := h5 α
    obtain ⟨u, hF⟩ : ∃ u : O, F = C u * w258717 G₀ := by
      refine ⟨F.coeff γ₀, map_injective _ hinj ?_⟩
      rw [map_mul, map_C, w002667, ← coeff_map O.subtype F γ₀, hFG, w730233, ← w393090]
      congr 1
      funext j
      exact w354342 _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨γ, hγ⟩ := hprim.2
    rw [coeff_map] at hγ
    obtain ⟨v, w573381⟩ := ((O.valuation_eq_one_iff (F.coeff γ)).2 hγ).exists_left_inv
    have w890153 : ∀ x ∈ Submodule.span O (Set.range (w553143 d (w258717 G₀))),
        u • x ∈ Submodule.span O (Set.range (w553143 d F)) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨β, rfl⟩ := hx
        refine Submodule.subset_span ⟨β, MvPolynomial.ext _ _ fun δ => ?_⟩
        rw [coeff_smul, he, he, smul_eq_mul, ← coeff_C_mul, ← hF]
      | zero =>
        rw [smul_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        rw [smul_add]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_comm]
        exact Submodule.smul_mem _ _ hx
    have hG₀ : ∀ l, G₀ l ∈ Submodule.span O (Set.range (w553143 d F)) := fun l => by
      have h := w890153 _ (w969539 γ l)
      rw [smul_smul, ← coeff_C_mul, ← hF] at h
      have h' := Submodule.smul_mem _ v h
      rwa [smul_smul, w573381, one_smul] at h'
    have hf₀ : f = ∑ l, f.coeff (α l) • G₀ l := by
      refine map_injective _ hinj (Eq.trans (w354342 _ ((hG _).2 ⟨hf, hfd.map _⟩)) ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, coeff_map]
    rw [hf₀]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hG₀ l)

end w675311
