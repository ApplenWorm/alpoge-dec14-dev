module
public import P.M66073
public import P.M12838
public import P.M21616
public import P.M85986
public import P.M55220

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField w387988.w897473 w439130.w843312

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem w924115 {S : Subalgebra k K} {z : K} (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (R := S) (x := (⟨z, hz⟩ : S))

theorem w280195 (𝓑 : v354052 k K) {O : ValuationSubring K}
    (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) {u : K} (hu : u ∈ O) :
    O.valuation (𝓑.t * 𝓑.D u) < 1 := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have w592256 := 𝓑.transcendental
  have w846707 : 𝓑.t ≠ 0 := w592256.ne_zero
  obtain ⟨π, hπ⟩ := w230218 k K 𝓑.t w592256 hfin O hO ⟨𝓑.t, ht⟩
  have w647456 : Transcendental k π := w867230.w437477 hO hπ
  have w710256 : FiniteDimensional k⟮π⟯ K := w477040.v805912 w592256 hfin w647456
  have w722440 : Transcendental k 𝓑.t⁻¹ := fun h => w592256 (IsAlgebraic.inv_iff.1 h)
  have w817353 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [w260052.w341737]; exact hfin
  have w598112 : 𝓑.t⁻¹ ∈ O := (O.mem_or_inv_mem 𝓑.t).resolve_left ht
  have hylt : O.valuation 𝓑.t⁻¹ < 1 := by
    have h1 : 1 < O.valuation 𝓑.t := by
      by_contra h
      exact ht ((O.valuation_le_one_iff _).1 (not_lt.1 h))
    exact (Valuation.one_lt_val_iff _ w846707).1 h1
  have w257393 : v607959 k K 𝓑.t⁻¹ X O := ⟨hO, w598112, by rwa [aeval_X]⟩
  have w092302 := (w327568 w520575 k K 𝓑.t⁻¹ X O π w722440 w817353 irreducible_X w257393 hπ).1
  have w575570 := w666997.w355651 w592256
    (w666997.w738760 w647456).1 u
  have w372603 := w666997.w355651 w592256
    (w666997.w738760 w722440).1 π
  have hau := w520575 k K 𝓑.t w592256 hfin O π hO hπ u hu
  set a := w189505 k K π u
  set b := w189505 k K 𝓑.t⁻¹ π
  have e1 : 𝓑.D u = a * 𝓑.D π := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential w575570
  have e2 : 𝓑.D π = b * 𝓑.D 𝓑.t⁻¹ := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential w372603
  have w694113 : 𝓑.D 𝓑.t⁻¹ = -(𝓑.t ^ 2)⁻¹ := by
    rw [Derivation.leibniz_inv, 𝓑.w308399, smul_eq_mul, mul_one, inv_pow]
  have hw : -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) ∈ O := O.neg_mem _ (O.mul_mem _ _ hau w092302)
  have heq : 𝓑.t * 𝓑.D u = π * -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) := by
    rw [e1, e2, w694113, aeval_X]
    field_simp [hπ.2.1]
  have hmem : 𝓑.t * 𝓑.D u ∈ O := heq ▸ O.mul_mem _ _ hπ.1 hw
  exact (hπ.2.2 _ hmem).2 ⟨_, hw, heq⟩

theorem w042857 (𝓑 : v354052 k K) {s : K} (hs : v024771 k 𝓑.t s)
    {O : ValuationSubring K} (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) :
    O.valuation (𝓑.t * s) < 1 := by
  let lam : Ω[K⁄k] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have w605702 : lam (s • KaehlerDifferential.D k K 𝓑.t) = s := by simp [lam, 𝓑.w308399]
  suffices h : ∀ w ∈ Submodule.span k
      {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}, O.valuation (𝓑.t * lam w) < 1 by
    have := h _ (w260052.w238397 hs O hO)
    rwa [w605702] at this
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D k K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, mul_left_comm, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 hc
    calc _ ≤ 1 * O.valuation (𝓑.t * 𝓑.D u) := by gcongr
      _ < 1 := by simpa using w280195             𝓑 hO ht hu
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, mul_add]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm, map_mul]
    have h1 : O.valuation (algebraMap k K c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
    calc _ ≤ 1 * O.valuation (𝓑.t * lam z) := by gcongr
      _ < 1 := by simpa using hz

theorem w155862 (𝓑 : v354052 k K) :
    LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2 :=
  linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
    (w260052.w231233 𝓑.transcendental) 𝓑.ω.linearIndependent

theorem w673542 (𝓑 : v354052 k K) (hsub : Subsingleton 𝓑.v185394) {l l' : Fin (𝓑.m + 1)}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hd : 𝓑.d l ≠ 1) (hd' : 𝓑.d l' ≠ 1) : l = l' := by
  have h1 := 𝓑.d_pos l hl
  have h2 := 𝓑.d_pos l' hl'
  have := Subsingleton.elim (α := 𝓑.v185394) ⟨l, ⟨0, by omega⟩⟩ ⟨l', ⟨0, by omega⟩⟩
  exact congrArg Sigma.fst this

def w861775 (𝓑 : v354052 k K) (l : Fin (𝓑.m + 1)) : ℕ × Fin (𝓑.m + 1) :=
  if l = 0 then (1, 0) else if 𝓑.d l = 1 then (0, l) else (0, 0)

theorem w494975 (𝓑 : v354052 k K) (hsub : Subsingleton 𝓑.v185394) : Function.Injective (w861775 𝓑) := by
  intro l l' h
  unfold w861775 at h
  by_cases h0 : l = 0 <;> by_cases w918091 : l' = 0 <;> by_cases h1 : 𝓑.d l = 1 <;> by_cases w860464 : 𝓑.d l' = 1 <;>
    simp_all [Prod.ext_iff]
  all_goals first
    | exact w673542 𝓑 hsub h0 w918091 h1 w860464
    | exact (h0 h.symm).elim
    | exact (w918091 h).elim
    | skip

theorem w958785 (𝓑 : v354052 k K) (hsub : Subsingleton 𝓑.v185394) :
    ∃ φ : Fin (Module.finrank k⟮𝓑.t⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = 𝓑.t) ∧ ∀ i,
      IsIntegral (Algebra.adjoin k {𝓑.t}) (φ i) ∧ IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (φ i / 𝓑.t) := by
  have hr : Module.finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have w846707 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let F : ℕ × Fin (𝓑.m + 1) → K := fun p => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2
  have w107972 : ∀ l, F (w861775 𝓑 l) = if l = 0 then 𝓑.t else if 𝓑.d l = 1 then 𝓑.ω l else 1 := by
    intro l
    unfold w861775
    split_ifs <;> simp [F, Algebra.smul_def, 𝓑.w692732]
  refine ⟨F ∘ w861775 𝓑 ∘ Fin.cast hr, ?_, ⟨Fin.cast hr.symm 0, ?_⟩, fun i => ?_⟩
  · exact ((w155862 𝓑).comp _ (w494975 𝓑 hsub)).comp _ (Fin.cast_injective hr)
  · simp [w107972]
  · simp only [Function.comp_apply, w107972]
    set l := Fin.cast hr i
    split_ifs with h0 h1
    · exact ⟨w924115 (Algebra.self_mem_adjoin_singleton k _), by rw [div_self w846707]; exact isIntegral_one⟩
    · refine ⟨w260052.w836458 𝓑 l, ?_⟩
      have := w260052.w977733 𝓑 l
      rwa [h1, pow_one] at this
    · exact ⟨isIntegral_one, by rw [one_div]; exact w924115 (Algebra.self_mem_adjoin_singleton k _)⟩

theorem w642079 : w302292 := by
  intro _ hSE w039027 w875129 k K _ _ _ _ x hx hfin hconst
  obtain ⟨𝓑, rfl, w387345⟩ := hSE k K ⟨⟨x, hx, hfin⟩, hconst⟩ x hx
  by_cases hsub : Subsingleton 𝓑.v185394
  · exact Or.inl (w958785 𝓑 hsub)
  · obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.1 hsub).exists_pair_ne
    have hinj : Function.Injective ![a, b] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    refine Or.inr ⟨𝓑.s ∘ ![a, b], (w875129 k K 𝓑).1.comp _ hinj, fun i => ⟨?_, fun O hO ht => ?_⟩⟩
    · exact (w039027 k K 𝓑.t _ 𝓑.transcendental hfin).1
        fun O hO _ => w260052.w238397 (w387345 _) O hO
    · exact w042857 𝓑 (w387345 _) hO ht

end w439130.v648205.w308999
