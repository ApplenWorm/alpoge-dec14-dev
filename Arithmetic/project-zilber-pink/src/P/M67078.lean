import Mathlib
import P.M33870
import P.M96595
import P.M43736
import P.M68724
import P.M46765
import P.M90195

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem w938701 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hp0 : p ≠ ⊥) (n : ℕ) :
    w484103 K L ψ (p ^ n) = (ψ (v254319 K L p) : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, w985646]
  | succ n ih =>
    have hpn : p ^ n ≠ ⊥ := pow_ne_zero n hp0
    rw [pow_succ, w782079 ψ hpn hp0, ih, w737408 ψ hp hp0, pow_succ]

private theorem w246444 {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (P : Ideal (𝓞 E)) [P.IsMaximal] :
    Ideal.relNorm (𝓞 K) P = (P.under (𝓞 K)) ^ P.inertiaDeg (𝓞 K) := by
  have : PerfectField (FractionRing (𝓞 K)) := inferInstance
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))

private theorem w931619 {K E L L' : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) (P : Ideal (𝓞 E)) (w022361 : P.IsMaximal) (hPQ : ((Q : ℕ) : 𝓞 E) ∉ P)
    (w092302 : ¬ w988379 K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), w484103 K L ψ (Ideal.relNorm (𝓞 K) P) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm P := by
  set p := P.under (𝓞 K) with w218842
  have w527694 : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField w527694 (RingOfIntegers.not_isField K)
  obtain ⟨P', w855790, w136494⟩ : ∃ P' : Ideal (𝓞 L'), P'.IsMaximal ∧ P'.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have w615143 : P'.under (𝓞 E) = P := (Ideal.LiesOver.over (P := P') (p := P)).symm
  have w361612 : P'.under (𝓞 K) = p := by rw [w218842, ← w615143, Ideal.under_under]
  have w378061 : P'.inertia Gal(L'/K) = ⊥ := w715210 w092302 P' w361612
  have w640914 : ¬ w988379 E L' P := by
    rintro ⟨w828684, w356388, w053512, w307765⟩
    apply w307765
    have := w356388
    have hK : w828684.inertia Gal(L'/K) = ⊥ :=
      w715210 w092302 w828684 (by rw [w218842, ← w053512, Ideal.under_under])
    rw [eq_bot_iff]
    intro σ hσ
    have h1 : σ.restrictScalars K ∈ w828684.inertia Gal(L'/K) := by
      rw [Ideal.mem_inertia] at hσ ⊢
      exact hσ
    rw [hK, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact AlgEquiv.restrictScalars_injective K (h1.trans rfl)
  have w812184 : ∀ a b : Gal(L'/E), a * b = b * a := fun a b =>
    AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
  set g := v254319 E L' P with w799495
  have hg : IsArithFrobAt (𝓞 E) g P' := w015166 w812184 w022361 w640914 P' w615143
  set F := v254319 K L' p with w517647
  have hF : IsArithFrobAt (𝓞 K) F P' := w015166 hab w527694 w092302 P' w361612
  have w295084 : g.restrictScalars K = F ^ P.inertiaDeg (𝓞 K) := by
    have h := w885112 (K := K) P' g hg F hF
    rw [w378061, Subgroup.mem_bot, w615143, mul_inv_eq_one] at h
    exact h
  set P'' := P'.under (𝓞 L) with w420973
  have w550608 : P''.under (𝓞 K) = p := by rw [Ideal.under_under, w361612]
  have w204204 : IsArithFrobAt (𝓞 K) (F.restrictNormal L) P'' :=
    w923181 P' F hF
  have w539827 : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' b
    rw [← map_mul, ← map_mul, hab]
  have w298197 : P''.inertia Gal(L/K) = ⊥ := by
    rw [w636409.w561362]
    have h1 : P'.ramificationIdx (𝓞 K) = 1 := w636409.w561362.mp w378061
    have h2 := Ideal.ramificationIdx_tower (R := 𝓞 K) (q := P'') (r := P')
    rw [h1] at h2
    exact Nat.eq_one_of_mul_eq_one_right h2.symm
  have w157204 : v254319 K L p = F.restrictNormal L := by
    rw [← w550608]
    exact w135951 w539827 P'' w298197 _ w204204
  refine ⟨g, ?_, ?_⟩
  · rw [w246444 P, w938701 ψ w527694 hp0, w157204, w295084]
    have h3 : (F ^ P.inertiaDeg (𝓞 K)).restrictNormal L =
        (F.restrictNormal L) ^ P.inertiaDeg (𝓞 K) :=
      map_pow (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L) F _
    rw [h3, map_pow, Units.val_pow_eq_pow_val]
  · have w877342 : ((Q : ℕ) : 𝓞 L') ∉ P' := by
      intro h
      apply hPQ
      rw [← w615143, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
    rw [w151570 g P' hg hζ w877342, w615143]

theorem w456388 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) {J : Ideal (𝓞 E)} (w513829 : J ≠ ⊥)
    (w417636 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}))
    (w012603 : ∀ P : Ideal (𝓞 E), P.IsMaximal → J ≤ P → ¬ w988379 K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), w484103 K L ψ (Ideal.relNorm (𝓞 K) J) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm J := by
  revert w513829 w417636 w012603
  refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
  · intro w513829
    exact absurd Ideal.zero_eq_bot w513829
  · intro x hx _ _ _
    rw [Ideal.isUnit_iff.mp hx]
    refine ⟨1, ?_, ?_⟩
    · rw [Ideal.relNorm_top, w985646]
      have h1 : ((1 : Gal(L'/E)).restrictScalars K).restrictNormal L = 1 :=
        map_one ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K))
      rw [h1, map_one, Units.val_one]
    · rw [← Ideal.one_eq_top, map_one, pow_one, one_smul]
  · intro B P hB hP ih w513829 w417636 w012603
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have w022361 : P.IsMaximal := ((Ideal.prime_iff_isPrime hP0).mp hP).isMaximal hP0
    have hB0 : B ≠ ⊥ := hB
    have hPQ' : IsCoprime P (Ideal.span {(Q : 𝓞 E)}) := w417636.of_mul_left_left
    have w898619 : IsCoprime B (Ideal.span {(Q : 𝓞 E)}) := w417636.of_mul_left_right
    have hPQ : ((Q : ℕ) : 𝓞 E) ∉ P := by
      intro h
      have h3 : P ⊔ Ideal.span {(Q : 𝓞 E)} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hPQ'
      exact w022361.ne_top (top_le_iff.mp
        (h3 ▸ sup_le le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr h)))
    have w843915 : ¬ w988379 K L' (P.under (𝓞 K)) := w012603 P w022361 Ideal.mul_le_left
    have w402266 : ∀ R : Ideal (𝓞 E), R.IsMaximal → B ≤ R →
        ¬ w988379 K L' (R.under (𝓞 K)) :=
      fun R hR w885552 => w012603 R hR (le_trans Ideal.mul_le_right w885552)
    obtain ⟨g1, h1, w860464⟩ := w931619 hab ψ hζ P w022361 hPQ w843915
    obtain ⟨g2, h2, h2'⟩ := ih hB0 w898619 w402266
    refine ⟨g1 * g2, ?_, ?_⟩
    · have w683593 : Ideal.relNorm (𝓞 K) P ≠ ⊥ := fun h => hP0 (Ideal.relNorm_eq_bot_iff.mp h)
      have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := fun h => hB0 (Ideal.relNorm_eq_bot_iff.mp h)
      rw [map_mul, w782079 ψ w683593 hnB, h1, h2]
      have h4 : ((g1 * g2).restrictScalars K).restrictNormal L =
          (g1.restrictScalars K).restrictNormal L * (g2.restrictScalars K).restrictNormal L :=
        map_mul ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K)) g1 g2
      rw [h4, map_mul, Units.val_mul]
    · rw [mul_smul, h2', smul_pow', w860464, map_mul, pow_mul]

end

end w507089

end v648205
