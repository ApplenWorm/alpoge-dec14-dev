module
public import P.M40813

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870

open NumberField IsDedekindDomain

namespace w299807

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def w484610 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def w384997 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (w484610 L K L' K')

private lemma w311590 (v : Fin g → Ω[K⁄L]) :
    w384997 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [w384997, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma w474139 (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    w384997 L K L' K' (k • x) = algebraMap K K' k • w384997 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

private lemma w793094 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma w372253 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma w228405 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

private lemma w640204 {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : w219925 L K g) (c : L) (hc : c ≠ 0) (S : ι → Subring K)
    (hcover : ∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) →
      ∃ k, S k ≤ O.toSubring)
    (w477261 : ∀ k, w620455 L (S k : Set K) (algebraMap L K c • m.w876779 L K)) :
    w705884 m := by
  refine ⟨L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb
  obtain ⟨hsq, -, -⟩ := hb
  have w227713 : ∀ x : L, algebraMap K K' (algebraMap L K x) = algebraMap L' K' (b x) :=
    fun x => RingHom.congr_fun hsq x
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => w227713 x
  refine ⟨b c, ?_, (map_ne_zero b).2 hc⟩
  simp only [w170831, Set.mem_setOf_eq]
  intro O hO hR
  let V : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := hO.1 }
  have hV : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ V.comap (algebraMap K K') := by
    intro a
    rw [ValuationSubring.mem_comap, w227713]
    exact hR (RingOfIntegers.mapRingHom b a)
  obtain ⟨k, hk⟩ := hcover _ hV
  obtain ⟨N, a, f, haf, hω⟩ := w477261 k
  have h1 : w384997 L K L' K' (m.w876779 L K) = m.w876779 L' K' := by
    rw [w219925.w876779, w219925.w876779, w474139, w311590]
    simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 := congrArg (w384997 L K L' K') hω
  rw [w474139, h1, map_sum, w227713] at h2
  unfold w620455
  refine ⟨N, fun j => algebraMap K K' (a j), fun j i => algebraMap K K' (f j i),
    fun j => ⟨?_, fun i => ?_⟩, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (haf j).1)
  · exact ValuationSubring.mem_comap.1 (hk ((haf j).2 i))
  · rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w474139, w311590]
    simp only [KaehlerDifferential.map_D]

private lemma w593215 {M : ℕ} (hM : 0 < M) {L F : Type} [Field L] [NumberField L] [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (m : w219925 L (w508860 hM ρ) g)
    (hcov : ∀ O : ValuationSubring (w508860 hM ρ), ∃ b, ∀ c,
      w944897 hM ρ c / w944897 hM ρ b ∈ O)
    (w477261 : ∀ b, ∃ (n : ℕ) (a : Fin n → w508860 hM ρ)
      (I : Fin n → Fin g → w935068 g M), (∀ j, a j ∈ w837537 hM ρ b) ∧
        m.w876779 L (w508860 hM ρ) = ∑ j, a j • w325040 hM ρ b (I j)) :
    w705884 m := by
  choose n a I ha w365541 using w477261
  have hsub : ∀ b, (Set.range fun c => w944897 hM ρ c / w944897 hM ρ b) ⊆
      (w353274 hM ρ b : Set (w508860 hM ρ)) :=
    fun b => Set.subset_union_right.trans Subring.subset_closure
  have hint : ∀ b (d : 𝓞 L), algebraMap L (w508860 hM ρ) (algebraMap (𝓞 L) L d) ∈
      w353274 hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hgen : ∀ b, ∀ x ∈ ({k | IsAlgebraic L k} ∪
      Set.range fun c => w944897 hM ρ c / w944897 hM ρ b),
      ∃ d : 𝓞 L, d ≠ 0 ∧
        algebraMap L (w508860 hM ρ) (algebraMap (𝓞 L) L d) * x ∈
          w353274 hM ρ b := by
    rintro b x (hx | hx)
    · obtain ⟨d, hd, hdx⟩ := w793094 hx
      exact ⟨d, hd, Subring.subset_closure (Or.inl hdx)⟩
    · exact ⟨1, one_ne_zero, by simpa using hsub b hx⟩
  choose d w579870 hdmem using fun p : (Σ b, Fin (n b)) =>
    w372253 (w353274 hM ρ p.1) (hint p.1) (hgen p.1)
      (ha p.1 p.2)
  have hD : algebraMap (𝓞 L) L (∏ p, d p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2
      (Finset.prod_ne_zero_iff.2 fun p _ => w579870 p)
  have w838079 : ∀ b j, algebraMap L (w508860 hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) *
      a b j ∈ w353274 hM ρ b := by
    intro b j
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨b, j⟩), map_mul, map_mul,
      mul_comm (algebraMap L _ (algebraMap (𝓞 L) L (d ⟨b, j⟩))), mul_assoc]
    exact mul_mem (hint b _) (hdmem ⟨b, j⟩)
  refine w640204 m _ hD (w353274 hM ρ) ?_ ?_
  · intro O hO
    obtain ⟨b, hb⟩ := hcov O
    refine ⟨b, Subring.closure_le.2 (Set.union_subset (fun x hx => w228405 O hO hx) ?_)⟩
    rintro _ ⟨c, rfl⟩
    exact hb c
  · intro b
    unfold w620455
    refine ⟨n b, fun j => algebraMap L _ (algebraMap (𝓞 L) L (∏ p, d p)) * a b j,
      fun j k => w944897 hM ρ (I b j k) / w944897 hM ρ b,
      fun j => ⟨w838079 b j, fun k => hsub b ⟨I b j k, rfl⟩⟩, ?_⟩
    rw [w365541 b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w325040, smul_smul]

end w299807

open w299807 in
public theorem w860835 : w299807 := by
  unfold w299807
  intro w667848 w951566 w855251 w265269 w694619 w838739
  unfold v055217 w668437
  intro n K _ A hpp S w926297 m hm
  obtain ⟨σ, Ω, w976298, w714837⟩ := hpp
  obtain ⟨M₀, w140021, w029221⟩ := w951566 A.dim
  have hM : 0 < 8 * M₀ := by omega
  have w376869 : 8 ∣ 8 * M₀ := dvd_mul_right 8 M₀
  obtain ⟨D, -, hL⟩ := w855251 (8 * M₀) hM w376869 A.dim (Module.finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, -, -, hi, hy, -, w537724, -⟩ := hL K A σ Ω S rfl rfl w976298 w714837 w926297
  obtain ⟨F, _, _, ρ, φ, hcone, hcomp⟩ :=
    w265269 (8 * M₀) hM w376869 K A σ Ω w976298 w714837 L j i y hi hy w537724
  obtain ⟨m', w721131, hcoeff, w075085⟩ :=
    w694619 A.dim K L A.v777681 (w508860 hM ρ) φ hcomp m
  refine (w838739 A.dim K L A.v777681 (w508860 hM ρ) φ m m' hcomp w721131 hcoeff
    w075085).1.1 ?_
  have hm' : m'.v703907 := by
    intro s
    rw [w075085 s]
    exact hm _
  exact w593215 hM ρ m' (w667848 A.dim (8 * M₀) hM Ω w976298 L i F ρ hcone)
    (w029221 (8 * M₀) hM (dvd_mul_left M₀ 8) Ω w976298 L i y hy F ρ hcone m' hm')

end w439130.w611278.w681870
