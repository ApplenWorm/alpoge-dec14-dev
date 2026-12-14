module
public import P.M29544
public import P.M04861
public import P.M60378
public import P.M94372
public import P.M38301
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial

namespace w789524

theorem w755552 {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hξ : ∃ l, ξ l ∉ Set.range (algebraMap E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with w414730
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have w062432 : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases w167635 : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := w167635
    obtain ⟨l, hl⟩ := hξ
    have h : ξ l = algebraMap E K (x l) := by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    exact hl ⟨x l, h.symm⟩
  · push_neg at w167635
    choose! p hp0 hpne using w167635
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := w062432.le hq'
    have w190203 : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at w190203
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) w190203

variable (S : w192698)

theorem w357244 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.v294081 L) (D : Derivation S.E L L) (hD : S.w911943 D δ ≠ 0) : (S.w213036 δ).Infinite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, β, hβ, w284969⟩ := w473788.v294081.w940428 S.homogeneous (δ : S.ω.v294081 L)
  have w863052 : ∀ a, S.w911943 D δ a = S.ω.v080867 a o β D := fun a =>
    S.G.w326862 S.homogeneous a _ w284969 hβ
  have hnc : ∃ l, β l ∉ Set.range (algebraMap S.E L) := by
    by_contra h
    push_neg at h
    apply hD
    funext a
    rw [w863052 a, Pi.zero_apply]
    simp only [w473788.v080867]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨c, hc⟩ := h l
    rw [← hc, Derivation.map_algebraMap, mul_zero]
  have w512847 := w755552 (E := S.E) hnc
  set Z := zeroLocus S.E (RingHom.ker (aeval β : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L)) with w508491
  have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval β q = 0 → aeval x q = 0 :=
    fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
  have hex : ∀ x ∈ Z, ∃ p : S.G.v294081 S.E, p.v753664 x ∧ p ∈ S.w213036 δ ∧ x o = 1 := by
    intro x hx
    have hxo : x o = 1 := by
      have := hmem x hx (X o - 1) (by simp [hβ.2.1])
      simpa [sub_eq_zero] using this
    obtain ⟨p, hp⟩ : ∃ p : S.G.v294081 S.E, p.v753664 x :=
      w473788.v294081.w345183 (ω := S.ω) S.homogeneous (fun i => by
        have := hmem x hx (map (algebraMap S.k S.E) (S.ρ i)) (by
          rw [aeval_map_algebraMap]; exact hβ.2.2 i)
        simpa [aeval_map_algebraMap] using this) ⟨o, hβ.1, by rw [hxo]; exact one_ne_zero⟩
    exact ⟨p, hp, (w473788.v294081.w486827 w284969 hp hβ.2.1 hxo).2 (hmem x hx), hxo⟩
  choose! pt w167635 using hex
  refine Set.infinite_of_injOn_mapsTo (f := pt) (fun x hx y hy hxy => ?_) (fun x hx => (w167635 x hx).2.1) w512847
  obtain ⟨hpx, -, hxo⟩ := w167635 x hx
  obtain ⟨hpy, -, hyo⟩ := w167635 y hy
  rw [hxy] at hpx
  obtain ⟨u, -, hu⟩ := hpx.w317189 hpy
  have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
  simpa [hu1] using hu.symm

theorem w126665 (w566471 : w178686) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [CharZero K] (P : S.G.v294081 K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hξ : S.ω.w402805 o ξ) (w704338 : P.v753664 ξ) (hK : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (C : IntermediateField S.E K) (w205870 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (w605702 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.v080867 a o ξ v = 0) :
    ∃ (n : ℕ) (δ : S.G.v294081 K), 0 < n ∧ (∀ (D' : Derivation S.E K K) i, ∑ a, lam i a • S.w911943 D' δ a = 0) ∧
      ∀ D : Derivation S.E K K, (∀ f ∈ C, D f = 0) → ∀ a, S.w911943 D δ a = n • S.ω.v080867 a o ξ D := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsScalarTower S.k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E K, IsScalarTower.algebraMap_apply S.E C K,
      ← IsScalarTower.algebraMap_apply S.k S.E C]
  have w863052 : ∀ (D' : Derivation S.E K K) a, S.w911943 D' P a = S.ω.v080867 a o ξ D' := fun D' a =>
    S.G.w326862 S.homogeneous a _ w704338 hξ
  obtain ⟨n, w201981, w504440, hn, w994389, hψ⟩ := w566471 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.closed S.E C K o ξ hξ hK w205870 p
    lam w605702
  obtain ⟨ψ, w524576⟩ : ∃ ψ : S.G.v294081 C, ψ.v753664 w504440 :=
    w473788.v294081.w345183 (ω := S.ω) S.homogeneous w994389.2.2 ⟨w201981, w994389.1, by rw [w994389.2.1]; exact one_ne_zero⟩
  have w700740 : ∀ (D' : Derivation S.E K K) a,
      S.w911943 D' (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        S.ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) D' := fun D' a =>
    S.G.w326862 S.homogeneous a _ (S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k C K) w524576)
      (w178686.w864281 (IsScalarTower.toAlgHom S.k C K) w994389)
  have w106186 : ∀ (D' : Derivation S.E K K) a,
      S.w911943 D' (n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        n • S.ω.v080867 a o ξ D' - S.ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) D' := by
    intro D' a
    rw [← w863052, ← w700740]
    show S.G.v489398 S.homogeneous a _ (n • P - _) = _
    rw [map_sub, map_nsmul]
    rfl
  refine ⟨n, n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ, hn, fun D' i => ?_,
    fun D hD a => ?_⟩
  · rw [Finset.sum_congr rfl fun a _ => by rw [w106186 D' a, smul_sub, smul_comm (lam i a) n],
      Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero]
    obtain ⟨w922812, w436532, w567796⟩ := w671996.w741882 (C := C) hK
    obtain ⟨Dc, w063846, v, w378312, hD⟩ := w458448.w196601 w567796 D'
    have w125360 : ∀ (z : Fin (S.r + 1) → K) o', ∑ a, lam i a • S.ω.v080867 a o' z D' =
        ∑ j, D' (algebraMap C K (w436532 j)) * ∑ a, lam i a • S.ω.v080867 a o' z (w063846 j) +
          ∑ a, lam i a • S.ω.v080867 a o' z v := by
      intro z o'
      have w745081 : ∀ a, S.ω.v080867 a o' z D' =
          ∑ j, D' (algebraMap C K (w436532 j)) * S.ω.v080867 a o' z (w063846 j) + S.ω.v080867 a o' z v := by
        intro a
        simp only [w473788.v080867]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (S.ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [w745081, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have w536362 : ∑ a, lam i a • S.ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [w473788.v080867, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [w125360, w125360, w536362, w605702 v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← w458448.w085128 S.ω lam w201981 w504440 (Dc j) (w063846 j) (w378312 j) i, hψ (w063846 j) (Dc j) (w378312 j) i,
      mul_smul_comm]
  · have w774950 : S.ω.v080867 a w201981 (fun l => algebraMap C K (w504440 l)) D = 0 := by
      simp only [w473788.v080867]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hD _ (w504440 l).2)
    rw [w106186, w774950, sub_zero]

end w789524

open w789524 w047818.v922250 in
theorem w997037 : w789524 := by
  intro CK w566471 w718370 S K _ _ _ _ P hP D hD0 w860526
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.k K).injective
  obtain ⟨o, ξ, hξ, w704338, hK⟩ := hP
  have w863052 : ∀ (D' : Derivation S.E K K) a, S.w911943 D' P a = S.ω.v080867 a o ξ D' := fun D' a =>
    S.G.w326862 S.homogeneous a _ w704338 hξ
  have hCK := CK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ hξ hK
  dsimp only at hCK
  obtain ⟨⟨m₁, e₁, hcon⟩, C, w659589, w485066⟩ := hCK
  have w798282 : w243684 (fun (D' : Derivation S.E K K) a => S.ω.v080867 a o ξ D') D := by
    have e : (fun (D' : Derivation S.E K K) a => S.ω.v080867 a o ξ D') = fun D' => S.w911943 D' P :=
      funext fun D' => funext fun a => (w863052 D' a).symm
    rw [e]
    exact w860526
  have w205870 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    have hfC : f ∈ C := w485066 f fun D' hD' => by
      obtain ⟨v, w573381⟩ := w671996.w141057 (C := C) D' fun c => (w659589 D').1 hD' c c.2
      rw [← w573381]
      exact hf v
    exact ⟨⟨f, hfC⟩, rfl⟩
  obtain ⟨m, p, e, lam, -, w477261, w441061⟩ := S.w308571 P
  have w717940 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := w441061 S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have w428092 : ∀ (w952561 : Fin S.ω.g → S.E) (t : Fin S.ω.g → S.E), ∑ a, w952561 a * t a = 0 →
      ∑ a, w952561 a • algebraMap S.E K (t a) = 0 := fun w952561 t h => by
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
  have w605702 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.v080867 a o ξ v = 0 := by
    intro v i
    have w573381 : w243684 (fun (D' : Derivation S.E K K) a => S.ω.v080867 a o ξ D') (v.restrictScalars S.E) :=
      (w659589 _).2 fun f hf => v.map_algebraMap (⟨f, hf⟩ : C)
    have hw := (hcon _).1 ⟨_, w573381, rfl⟩
    refine w435602 (lam i) _ (fun j => w428092 _ _ ?_) hw
    obtain ⟨w665140, -, w319989⟩ := (hcon _).2 (Submodule.subset_span ⟨j, rfl⟩)
    have w169380 : ∀ a, S.w911943 w665140 P a = algebraMap S.E K (e₁ j a) := fun a => by
      rw [w863052]
      exact congrFun w319989 a
    exact (w717940 _).2 ((w477261 (e₁ j)).1 ⟨w665140, funext w169380⟩) i
  obtain ⟨n, δ, hn, w384748, w321252⟩ := w126665 S w566471 P hξ w704338 hK C w205870 lam w605702
  have w678242 : S.w788159 P δ := by
    intro w952561 w078144 D'
    refine w435602 w952561 _ (fun j => w428092 _ _ ?_) ((w441061 K _).1 (w384748 D'))
    exact w078144 (e j) ((w477261 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
  have w713276 : S.w911943 D δ ≠ 0 := by
    intro h0
    apply hD0
    have hw0 : ∀ a, S.ω.v080867 a o ξ D = 0 := fun a => by
      have h := congrFun h0 a
      rw [w321252 D ((w659589 D).1 w798282) a, Pi.zero_apply] at h
      exact (smul_eq_zero.1 h).resolve_left hn.ne'
    have w218222 := S.spanning K o ξ hξ (D.restrictScalars S.k) hw0
    refine Derivation.ext fun f => ?_
    have hf : f ∈ IntermediateField.adjoin S.E (Set.range ξ) := hK ▸ IntermediateField.mem_top
    exact w671996.w715105 D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact w218222 l)
      (isAlgebraic_algebraMap (⟨f, hf⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have hinf := w357244 S δ D w713276
  obtain ⟨c₀, hc₀⟩ := hinf.nonempty
  have hsub := w718370 S K K P δ ⟨o, ξ, hξ, w704338, hK⟩ w678242
  haveI : Infinite (S.w213036 δ) := hinf.to_subtype
  exact Infinite.of_injective (fun c : S.w213036 δ => (⟨c - c₀, hsub c c.2 c₀ hc₀⟩ : S.w885065 P))
    fun c c' h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))

end w387988.w430892
