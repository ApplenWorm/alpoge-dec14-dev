import P.M69091
import P.M48658

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w248003.w971503
open Matrix w581521.L w581521.LT w581521.LT.A.K w581521.w209888.R w581521.w608183 Polynomial
open Algebra (adjoin)
open w209888 (w579530 v657442)
open w926680 (w871141)

theorem v709014 {n : ℕ} {M e : w427199 n ℂ} (d : v593690 M) (i : e * e = e) (c : Commute M e) : (minpoly ℂ (M * e)).Separable := by
  have d' : v593690 (M * e) := fun W h => d W fun μ v k => sub_add_cancel v (e *ᵥ v) ▸ add_mem
    (h 0 _ (by rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, zero_smul]))
    (h μ _ (by rw [← mulVec_mulVec, mulVec_mulVec v, i, w690420 c, k, mulVec_smul]))
  refine ((separable_prod_X_sub_C_iff' (f := id) (s := (M * e).finite_spectrum.toFinset)).2 fun _ _ _ _ h => h).of_dvd
    (minpoly.dvd ℂ _ (d'.ext fun μ v k => ?_))
  rw [w468006 _ _ μ v k, zero_mulVec, smul_eq_zero, or_iff_not_imp_right]
  exact fun z => (eval_prod _ _ _).trans (Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (w309092.2 ⟨v, z, k⟩)) (by simp))

theorem w883369 (w485162 : F.w814132) : w248003.w792789 := by
  intro D U y e 𝔱 B a f d w109547 fa ⟨ker, ⟨f1, _, _, f2, _⟩, d0, _, d1⟩ le
  have σ := w569572 w485162 w109547
  replace fa := w887058.1 fa
  have N := w190160 (L := D.L) (V := 𝔱) fun t m => w947396 (W := U) fun b k => by
    obtain ⟨u, p, c, q, rfl⟩ := Submodule.mem_sup.1 (le m)
    rw [w512220, add_mulVec, w605519 c, w860166.1 q b k, neg_zero, add_zero]
    exact (w345817 w109547.1).2.1 u p b (w510716 k)
  have w592850 := w451526 ((ker _).1.2 (w567354 _))
  have w122443 : ∀ x, x ∈ v015092 𝔱 ↔ ad D.L ℂ (w512442 _ (w684624 a)) *ᵥ x = 0 := fun x => ⟨w210872 (V := ⊥) (fun b m => (w894268 _ b).symm.trans
    ((congrArg _ ((ker b).1.1 m)).trans (map_zero _))) x, fun k => w101330.2 fun φ => (ker _).1.2 (v054334 φ k)⟩
  have w934057 : ∀ t ∈ v015092 𝔱, ad D.L ℂ t ∈ adjoin ℂ {ad D.L ℂ (w512442 _ (w684624 a))} := (w121806 (S := (adjoin ℂ
    {ad D.L ℂ (w512442 _ (w684624 a))}).toSubmodule.comap (w447472 D.L ℂ))).2 fun t m => by
      change ad D.L ℂ _ ∈ adjoin ℂ _
      rw [w953561, w953561]
      exact Algebra.adjoin_le (S := ((adjoin ℂ {(ad D.L ℚ (w684624 a)).map (algebraMap ℚ ℂ)}).restrictScalars ℚ).comap
        (Algebra.ofId ℚ ℂ).mapMatrix) (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton ℂ _)) ((ker t).2 m)
  have w207706 : aeval (ad D.L ℂ (w512442 _ (w684624 a))) (f.map (algebraMap ℤ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, show ad D.L ℂ (w512442 _ (w684624 a)) = (Algebra.ofId ℤ ℂ).mapMatrix (ad D.L ℤ a) by
      ext i j; simp [ad, w512442, w684624, Matrix.sum_apply, -zsmul_eq_mul]; simp only [zsmul_eq_mul], aeval_algHom_apply, f2, map_zero]
  have w537118 := fun τ : ℂ ≃+* ℂ => w127979 τ (w684624 a)
  generalize w512442 _ (w684624 a) = A at w592850 w122443 w934057 w207706 w537118
  have dg := w210344 (Separable.of_dvd (by
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 d1
    refine ⟨C (d : ℂ)⁻¹ * u.map (algebraMap ℤ ℂ), C (d : ℂ)⁻¹ * v.map (algebraMap ℤ ℂ), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, k,
      Polynomial.map_natCast, ← map_natCast C, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), map_one]) (minpoly.dvd ℂ _ w207706))
  have w085426 : ∀ s ∈ v015092 𝔱, ∀ t ∈ v015092 𝔱, ad D.L ℂ s *ᵥ t = 0 := fun s p t q => w063307 D.mem (w934057 s p) ((w122443 t).1 q)
  obtain ⟨R⟩ := w767095 _ D.L ℂ _ ⟨_, D.mem⟩ w085426 fun x m => (w122443 x).2 (by
    obtain ⟨M, -, k⟩ := dg.v308409 0
    simp only [zero_smul, sub_zero] at k
    rw [← k x, w605519 A x, mulVec_neg, (w122443 _).1 (w344644.1 m A w592850), neg_zero, mulVec_zero])
  have c : ∀ t ∈ v015092 𝔱, ad D.L ℂ t * e = e * ad D.L ℂ t := fun t m => ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (fa.v473848 σ (N t m) x).symm
  have eT : ∀ b, b ∈ w368920 e 𝔱 ↔ e *ᵥ b = b ∧ b ∈ v015092 𝔱 := fun b =>
    ⟨by rintro ⟨t, m, rfl⟩; exact ⟨fa.w221971 t, w327595 R c m⟩, fun k => ⟨b, k.2, k.1⟩⟩
  have z : ∀ x ∈ w368920 e 𝔱, (∀ i, e *ᵥ R.z i = R.z i → R.α i x = 0) → x = 0 := fun x m h => by
    obtain ⟨p, q⟩ := (eT x).1 m
    have : ad D.L ℂ x * e = 0 := w325698 R (fun t o => by rw [← mulVec_mulVec, w085426 x q _ (w327595 R c o), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain k | k := w258246 R fa.id c i
      · rw [k, ((R.w648953 x q).2 i).1, h i k, zero_smul]
      · rw [k, mulVec_zero]
    exact fa.w382957 σ p fun b k => w820623 (by rw [← k, mulVec_mulVec, this, zero_mulVec])
  refine ⟨⟨R⟩, ⟨fun b => (eT b).trans (and_congr_right fun k => ⟨fun m s p => w085426 s ((eT s).1 p).2 b m, fun h => (w122443 b).2
    ((fa.v089970 σ (N A w592850) k).trans (h _ ⟨A, w592850, rfl⟩))⟩), fun s m => v709014 (dg.v376620 (w934057 s ((eT s).1 m).2)) fa.id (c s ((eT s).1 m).2)⟩,
    fun b m => ((eT b).1 m).2, le_antisymm (fun b m => ⟨b, w227722.ge ⟨((eT b).1 m).2, ((eT b).1 m).1 ▸ fa.le b⟩, ((eT b).1 m).1⟩)
      (Submodule.map_mono (w227722.trans_le inf_le_left)), ?_⟩
  intro F
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x m =>
    IsIntegral.tower_top (R := ℤ) ⟨f, f1, aeval_eq_zero_of_mem_rootSet m⟩
  have w : ∀ τ : ℂ ≃+* ℂ, w822690 F τ (.refl ℂ) → ∀ i, ∃ t : ℂ, τ ∘ R.z i = t • R.z i := fun τ h i => w750254 R i fun s m => by
    have k := ((R.w648953 A w592850).2 i).1
    obtain ⟨ψ, p⟩ := w804949 (w934057 s m)
    rw [p (R.α i A) _ (by
      rw [← w537118 τ, ← w275882, k, w988095, w537118, h _ (IntermediateField.subset_adjoin ℚ _ (f1.mem_rootSet.2 (by
        have := w468006 _ (f.map (algebraMap ℤ ℂ)) _ _ k
        rw [w207706, zero_mulVec, eq_comm, smul_eq_zero] at this
        exact (eval_map_algebraMap f _).symm.trans (this.resolve_right (w449191 R i)))))]; rfl),
      smul_left_injective ℂ (w449191 R i) ((p _ _ k).symm.trans ((R.w648953 s m).2 i).1)]
  have g : ∀ τ : ℂ ≃+* ℂ, w822690 F τ (.refl ℂ) → e = e.map τ := fun τ h => by_contra fun q => by
    have k : ∀ i, e *ᵥ R.z i = 0 := fun i => (w258246 R fa.id c i).resolve_left fun k => w421590 τ (w449191 R i) (by
      obtain ⟨t, p⟩ := w τ h i
      rw [← zero_mulVec (τ ∘ R.z i), ← fa.w775305 σ (fa.map τ fun _ _ => w400170 _) q, ← mulVec_mulVec, ← w768982, k, p, mulVec_smul, k])
    obtain ⟨x, x1, w838305⟩ := fa.ex
    refine w838305 (z x ((eT x).2 ⟨x1, (w117699 R x).2 fun i => ?_⟩) fun i o => (w449191 R i (o.symm.trans (k i))).elim)
    rw [← x1, mulVec_mulVec, w325698 R (M := R.π i * e) (N := 0) (fun t o => by
      rw [← mulVec_mulVec, w308164 R i (w327595 R c o), zero_mulVec]) (fun j => by
        rw [← mulVec_mulVec, k, mulVec_zero, zero_mulVec]), zero_mulVec]
  refine ⟨fun i j => w777801.w130735 fun τ h => (congrFun₂ (g τ h) i j).symm, fun ν ⟨m, q⟩ l => w777801.w130735 fun τ h => ?_⟩
  obtain ⟨p, o⟩ := (eT ν).1 m
  refine congrFun (sub_eq_zero.1 (z (τ ∘ ν - ν) (sub_mem ((eT _).2 ⟨by rw [g τ h, ← w768982, p], w400170 τ o⟩) m) fun i k => ?_)) l
  obtain ⟨r, u⟩ := q _ (w309092.2 ⟨_, w449191 R i, by rw [← mulVec_mulVec, k, ((R.w648953 ν o).2 i).1]⟩)
  obtain ⟨t, s⟩ := w τ h i
  rw [map_sub, sub_eq_zero]
  refine smul_left_injective ℂ (w421590 τ (w449191 R i)) (show _ • _ = _ • _ from ?_)
  rw [u, ← map_ratCast τ, ← u, ← w988095, ← ((R.w648953 ν o).2 i).1, w275882, s, mulVec_smul, ((R.w648953 _ (w400170 τ o)).2 i).1, smul_comm]

end w581521.w248003.w971503
