module
public import P.M32514
public import P.M05165
public import P.M04861
public import P.M44924
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w387988.w430892.w121596
open MvPolynomial w439130.w408040

private theorem w470785 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem w465852 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w004575 {k : Type} [Field k] {n g : ℕ} {e : Fin n → Fin g → k}
    (he : LinearIndependent k e) :
    ∃ lam : Fin g → Fin n → k, ∀ i j, ∑ a, e i a * lam a j = if i = j then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc) i
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun a j => g' (Pi.single a 1) j, fun i j => ?_⟩
  have h1 : e i = ∑ a, e i a • (Pi.single a (1 : k) : Fin g → k) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : e i = f (Pi.single i 1) := by
    simp [f, Fintype.linearCombination_apply, Pi.single_apply]
  have h3 : g' (e i) = Pi.single i 1 := by
    rw [h2, ← LinearMap.comp_apply, hg', LinearMap.id_apply]
  have h4 : ∑ a, e i a * g' (Pi.single a 1) j = g' (e i) j := by
    conv_rhs => rw [h1]
    simp [map_sum, map_smul, Finset.sum_apply]
  rw [h4, h3, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private def w186785 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (z : Fin (n + 1) → K) (b : Fin (n + 1))
    (q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) (D : Derivation k K K) : K :=
  ∑ l, aeval (fun j => z j / z b) (q l) * D (z l / z b)

private theorem w484560 {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}
    (B : Module.Basis (Fin m) K (Derivation k K K)) (D : Derivation k K K) (z : Fin (n + 1) → K) (b : Fin (n + 1))
    (q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) :
    w186785 z b q D = ∑ j, B.repr D j * w186785 z b q (B j) := by
  have hΔ : ∀ t, D t = ∑ j, B.repr D j * B j t := fun t => by
    have h := congrArg (fun D' : Derivation k K K => (D' : K →ₗ[k] K) t) (B.sum_repr D)
    simp only [Derivation.coe_sum_linearMap, LinearMap.sum_apply,
      Derivation.coe_smul_linearMap, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul] at h
    exact h.symm
  simp only [w186785, hΔ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem w694369 {k L : Type} [Field k] [Field L] [Algebra k L] {n q : ℕ}
    (z Y : Fin (n + 1) → L) (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k)
    (Q : Fin q → Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) (κ : Fin q → k) :
    ∑ l, aeval z (P l - ∑ a, C (κ a) * Q a l) * Y l =
      ∑ l, aeval z (P l) * Y l - ∑ a, algebraMap k L (κ a) * ∑ l, aeval z (Q a l) * Y l := by
  simp only [map_sub, map_sum, map_mul, aeval_C, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring

private theorem w045336 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {ζ : Fin (n + 1) → K} {o : Fin (n + 1)} (ho : ζ o ≠ 0) {f : K}
    (hf : ∀ b, ζ b ≠ 0 → f ∈ Algebra.adjoin k (Set.range fun l => ζ l / ζ b)) : IsAlgebraic k f := by
  classical
  by_contra hna
  have hnot : f ∉ (integralClosure k K).toSubring := fun h => hna (IsIntegral.isAlgebraic h)
  haveI : IsIntegrallyClosedIn (integralClosure k K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)
  obtain ⟨V, w410659, w118556⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  have hk : ∀ t : k, algebraMap k K t ∈ V := fun t =>
    w410659 (show algebraMap k K t ∈ (integralClosure k K).toSubring from isIntegral_algebraMap)
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => V.valuation (ζ l)) ⟨o, Finset.mem_univ _⟩
  have hvo : V.valuation (ζ o) ≠ 0 := (Valuation.ne_zero_iff _).2 ho
  have w543378 : ζ b ≠ 0 := by
    intro h0
    have h1 := hb o (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact hvo (le_antisymm h1 zero_le')
  have hmem : ∀ l, ζ l / ζ b ∈ V := by
    intro l
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hb l (Finset.mem_univ _)) zero_le'
  exact w118556 (Algebra.adjoin_induction (p := fun x _ => x ∈ V) (fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hmem l)
    hk (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) (hf b w543378))

private theorem w019208 (S : w192698) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K} (hζ : S.ω.v079265 o ζ) {f : K} (w741467 : IsAlgebraic S.k f)
    (hf : ∀ b, ζ b ≠ 0 → f ∈ Algebra.adjoin S.k (Set.range fun l => ζ l / ζ b)) :
    f ∈ Set.range (algebraMap S.k K) := by
  classical
  let P₀ : S.ω.v294081 S.k := (0 : S.G.v294081 S.k)
  obtain ⟨b, e, he, hPe⟩ := w473788.v294081.w940428 S.homogeneous P₀
  obtain ⟨u, hu, hxu⟩ := w473788.v294081.v753664.w317189 hPe (w473788.v294081.w627354 P₀)
  have w307406 : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (N : ℕ), q.IsHomogeneous N → aeval ζ q = 0 →
      aeval e q = 0 := fun q N hq h0 => by
    have h1 := hζ.2.2 S.k P₀ q N hq h0
    rw [hxu, w465852 hq, mul_eq_zero] at h1
    exact h1.resolve_left (pow_ne_zero _ hu)
  have hb : ζ b ≠ 0 := fun h0 => by
    have h1 := w307406 (X b) 1 (isHomogeneous_X _ _) (by rw [aeval_X, h0])
    rw [aeval_X, he.2.1] at h1
    exact one_ne_zero h1
  have hfb := hf b hb
  rw [Algebra.adjoin_range_eq_range_aeval] at hfb
  obtain ⟨a, ha⟩ := hfb
  replace ha : aeval (fun l => ζ l / ζ b) a = f := ha
  have hint := w741467.isIntegral
  let A : MvPolynomial (Fin (S.r + 1)) S.k := Polynomial.aeval a (minpoly S.k f)
  have hA : aeval (fun l => ζ l / ζ b) A = 0 := by
    change aeval (fun l => ζ l / ζ b) (Polynomial.aeval a (minpoly S.k f)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (aeval (fun l => ζ l / ζ b) a) (minpoly S.k f) = 0
    rw [ha, minpoly.aeval]
  obtain ⟨A', w720850, w261018⟩ := w810767 A b A.totalDegree le_rfl
  have w604343 : aeval ζ A' = 0 := by
    have w387345 : ζ = ζ b • (fun l => ζ l / ζ b) := funext fun l => by
      simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hb]
    rw [w387345, w465852 w720850, w261018 K _ (by simp [hb]), hA, mul_zero]
  have w703266 : aeval e A = 0 := by
    rw [← w261018 S.k e he.2.1]
    exact w307406 A' _ w720850 w604343
  have w432456 : Polynomial.aeval (aeval e a) (minpoly S.k f) = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact w703266
  have w795580 := Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint)
    (x := aeval e a) (by simpa [Polynomial.IsRoot, Polynomial.coe_aeval_eq_eval] using w432456)
  have hq : (minpoly S.k f).leadingCoeff = 1 := minpoly.monic hint
  have hx : Polynomial.aeval f (minpoly S.k f) = 0 := minpoly.aeval _ _
  rw [Polynomial.eq_X_add_C_of_degree_eq_one w795580, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx
  exact ⟨-(minpoly S.k f).coeff 0, by rw [map_neg]; exact hx.symm⟩

theorem w199175 (w361493 : w623583) (hT : w259350) (S : w192698)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}
    (hζ : S.ω.v079265 o ζ) {m : ℕ} {ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k} (w784983 : v178736 ρ₁)
    (w799057 : S.w431533 ρ₁) {p : ℕ} {c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k}
    (hc : S.w050137 ρ₁ c) :
    ∃ (κ : Fin p → Fin S.ω.g → S.k) (μ : Fin S.ω.g → Fin p → S.k), ∀ (L : Type) [Field L] [Algebra S.k L]
      (x y : Fin (S.r + 1) → L) (b : Fin (S.r + 1)), v732650 ρ₁ x y → x b = 1 → y b = 0 →
      (∀ i, ∑ l, aeval x (c i b l) * y l = ∑ a, algebraMap S.k L (κ i a) * ∑ l, aeval x (S.ω.c a b l) * y l) ∧
      ∀ a, ∑ l, aeval x (S.ω.c a b l) * y l = ∑ i, algebraMap S.k L (μ a i) * ∑ l, aeval x (c i b l) * y l := by
  classical
  obtain ⟨Φ⟩ := w361493 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o ζ hζ
  obtain ⟨μ, hμ⟩ := hc
  have w301403 : ζ o = 1 := hζ.1.2.1
  have w963645 : ζ o ≠ 0 := by rw [w301403]; exact one_ne_zero
  let Ω := AlgebraicClosure K
  let w508956 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := w508956.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (w508956.commutes c).symm
  have hcomp : ∀ (z : Fin (S.r + 1) → K) (q : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun l => algebraMap K Ω (z l)) q = algebraMap K Ω (aeval z q) := fun z q =>
    w470785 (IsScalarTower.toAlgHom S.k K Ω) z q
  have w976298 : ∀ (D : Derivation S.k K K) (b : Fin (S.r + 1)), ζ b ≠ 0 →
      (∀ a, algebraMap K Ω (w186785 ζ b (S.ω.c a b) D) =
        ∑ i, μ a i • algebraMap K Ω (w186785 ζ b (c i b) D)) ∧
      ∀ i b', ζ b' ≠ 0 → w186785 ζ b (c i b) D = w186785 ζ b' (c i b') D := by
    intro D b hb
    obtain ⟨D₁, w731726⟩ := w671996.w924966 (E := S.k) (C := K) (K := Ω) D
    have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
      w671996.w787316 D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
    obtain ⟨w231642, w838659⟩ := w671996.w141057 (E := S.k) (C := S.E) (K := Ω) D₁ hE
    have w252782 : ∀ t : K, w231642 (algebraMap K Ω t) = algebraMap K Ω (D t) := fun t => by rw [w838659, w731726]
    have hconv : ∀ (z : Fin (S.r + 1) → K) (q : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k),
        ∑ l, aeval (fun j => algebraMap K Ω (z j)) (q l) * w231642 (algebraMap K Ω (z l)) =
          algebraMap K Ω (∑ l, aeval z (q l) * D (z l)) := fun z q => by
      simp only [hcomp, w252782, map_sum, map_mul]
    have hxb : algebraMap K Ω (ζ b / ζ b) = 1 := by rw [div_self hb, map_one]
    have w387345 : (fun l => ζ l / ζ b) = (ζ b)⁻¹ • ζ := funext fun l => by simp [div_eq_inv_mul]
    have w992962 : ∀ i, aeval (fun l => algebraMap K Ω (ζ l / ζ b)) (S.ρ i) = 0 := fun i => by
      obtain ⟨e, he⟩ := S.homogeneous i
      rw [hcomp (fun l => ζ l / ζ b), w387345, w465852 he, hζ.1.2.2 i, mul_zero, map_zero]
    have hx0 : (fun l => algebraMap K Ω (ζ l / ζ b)) ≠ 0 := fun h => by
      have h1 := congrFun h b
      rw [hxb] at h1
      exact one_ne_zero h1
    have w247388 := (w030709 S hΛ w784983 w799057 hx0).1 w992962
    obtain ⟨-, hD⟩ := hμ Ω b (fun l => algebraMap K Ω (ζ l / ζ b)) (hΛ b) hxb w247388
    obtain ⟨h1, h2⟩ := hD w231642
    refine ⟨fun a => ?_, fun i b' hb' => ?_⟩
    · have h := h1 a
      simp only [w473788.v080867, hconv] at h
      exact h
    · have hq : ∀ j, algebraMap K Ω (ζ j / ζ b) / algebraMap K Ω (ζ b' / ζ b) =
          algebraMap K Ω (ζ j / ζ b') := fun j => by
        rw [← map_div₀]
        congr 1
        field_simp
      have h := h2 i b' ((map_ne_zero _).2 (div_ne_zero hb' hb))
      simp only [w252018, hΛ b', Finset.notMem_empty, if_false, hq, hconv] at h
      exact (algebraMap K Ω).injective h
  have w245832 : ∀ D i b, ζ b ≠ 0 → w186785 ζ b (c i b) D = w186785 ζ o (c i o) D := fun D i b hb =>
    ((w976298 D o w963645).2 i b hb).symm
  have w703229 : ∀ D a b, ζ b ≠ 0 → w186785 ζ b (S.ω.c a b) D = w186785 ζ o (S.ω.c a o) D := by
    intro D a b hb
    apply (algebraMap K Ω).injective
    rw [(w976298 D b hb).1 a, (w976298 D o w963645).1 a]
    exact Finset.sum_congr rfl fun i _ => by rw [(w976298 D b hb).2 i o w963645]
  have hW : ∀ j a, w186785 ζ o (S.ω.c a o) (Φ.D j) = algebraMap S.k K (Φ.e j a) := by
    intro j a
    rw [← Φ.w164313 j a]
    simp only [w186785, w473788.v080867, w301403, div_one]
  have hf : ∀ i j, ∃ F : S.k, w186785 ζ o (c i o) (Φ.D j) = algebraMap S.k K F := by
    intro i j
    have hadj : ∀ b, ζ b ≠ 0 →
        w186785 ζ o (c i o) (Φ.D j) ∈ Algebra.adjoin S.k (Set.range fun l => ζ l / ζ b) := by
      intro b hb
      rw [← w245832 (Φ.D j) i b hb]
      refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (Φ.regular b (hΛ b) j l)
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨c i b l, rfl⟩
    obtain ⟨F, hF⟩ := w019208 S hζ (w045336 w963645 hadj) hadj
    exact ⟨F, hF.symm⟩
  choose F hF using hf
  obtain ⟨lam, w605702⟩ := w004575 Φ.independent
  let κ : Fin p → Fin S.ω.g → S.k := fun i a => ∑ j', F i j' * lam a j'
  have hκ : ∀ i j, ∑ a, algebraMap S.k K (κ i a) * algebraMap S.k K (Φ.e j a) = algebraMap S.k K (F i j) := by
    intro i j
    simp only [← map_mul, ← map_sum]
    congr 1
    calc ∑ a, κ i a * Φ.e j a = ∑ j', F i j' * ∑ a, Φ.e j a * lam a j' := by
          simp only [κ, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = F i j := by simp [w605702]
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap S.k S.E)
    (LinearMap.ker_eq_bot.2 (algebraMap S.k S.E).injective)
  let μ' : Fin S.ω.g → Fin p → S.k := fun a i => π (μ a i)
  have hμ' : ∀ j a, ∑ i, algebraMap S.k K (μ' a i) * algebraMap S.k K (F i j) =
      algebraMap S.k K (Φ.e j a) := by
    intro j a
    have hE : algebraMap S.k S.E (Φ.e j a) = ∑ i, F i j • μ a i := by
      apply (algebraMap S.E Ω).injective
      have h := (w976298 (Φ.D j) o w963645).1 a
      simp only [hW, hF, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] at h
      simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [h]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := congrArg π hE
    have w601777 : π (algebraMap S.k S.E (Φ.e j a)) = Φ.e j a := LinearMap.congr_fun hπ (Φ.e j a)
    rw [w601777, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    simp only [← map_mul, ← map_sum]
    congr 1
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hA : ∀ D i, w186785 ζ o (c i o) D =
      ∑ a, algebraMap S.k K (κ i a) * w186785 ζ o (S.ω.c a o) D := by
    intro D i
    simp only [w484560 Φ.D D, hF, hW, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hκ i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hB : ∀ D a, w186785 ζ o (S.ω.c a o) D =
      ∑ i, algebraMap S.k K (μ' a i) * w186785 ζ o (c i o) D := by
    intro D a
    simp only [w484560 Φ.D D, hF, hW, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hμ' j a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨κ, μ', fun L _ _ x y b hxy hxb hyb => ⟨fun i => ?_, fun a => ?_⟩⟩
  · have hyp : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b)
        (c i b l - ∑ a, C (κ i a) * S.ω.c a b l) * D (ζ l / ζ b) = 0 := by
      intro D
      rw [w694369 (fun j => ζ j / ζ b) (fun l => D (ζ l / ζ b)) (c i b) (fun a => S.ω.c a b) (κ i),
        sub_eq_zero]
      by_cases hb : ζ b = 0
      · simp [hb]
      · show w186785 ζ b (c i b) D = ∑ a, algebraMap S.k K (κ i a) * w186785 ζ b (S.ω.c a b) D
        rw [w245832 D i b hb, hA D i]
        exact Finset.sum_congr rfl fun a _ => by rw [w703229 D a b hb]
    have h := hT S hΛ K o ζ hζ (Fin m) ρ₁ w784983 w799057 L x y b hxy hxb hyb
      (fun l => c i b l - ∑ a, C (κ i a) * S.ω.c a b l) hyp
    rwa [w694369 x y (c i b) (fun a => S.ω.c a b) (κ i), sub_eq_zero] at h
  · have hyp : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b)
        (S.ω.c a b l - ∑ i, C (μ' a i) * c i b l) * D (ζ l / ζ b) = 0 := by
      intro D
      rw [w694369 (fun j => ζ j / ζ b) (fun l => D (ζ l / ζ b)) (S.ω.c a b) (fun i => c i b) (μ' a),
        sub_eq_zero]
      by_cases hb : ζ b = 0
      · simp [hb]
      · show w186785 ζ b (S.ω.c a b) D = ∑ i, algebraMap S.k K (μ' a i) * w186785 ζ b (c i b) D
        rw [w703229 D a b hb, hB D a]
        exact Finset.sum_congr rfl fun i _ => by rw [w245832 D i b hb]
    have h := hT S hΛ K o ζ hζ (Fin m) ρ₁ w784983 w799057 L x y b hxy hxb hyb
      (fun l => S.ω.c a b l - ∑ i, C (μ' a i) * c i b l) hyp
    rwa [w694369 x y (S.ω.c a b) (fun i => c i b) (μ' a), sub_eq_zero] at h

end w387988.w430892.w121596
