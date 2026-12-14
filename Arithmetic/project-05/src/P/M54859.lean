module
public import P.M37522
public import P.M27321
public import P.M18251
public import P.M35996
import P.M19194
import P.M56140
import P.M43385
import P.M16151

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

variable {r : ℕ}

section Values
variable {K F : Type} [Field K] [Field F] (φ : w439130.V.v294081 K F)

private theorem w221808 [CharZero K] [CharZero F] (q : ℚ) (hq : (q : K) ∈ φ.A) :
    φ.val (q : K) = q := by
  have hd : ((q.den : ℤ) : K) ∈ φ.A := intCast_mem φ.A _
  have hnum : ((q.den : ℤ) : K) * (q : K) = (q.num : K) := by
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hmul : ((q.den : ℤ) : F) * φ.val (q : K) = q.num := by
    rw [← φ.v245946 (q.den : ℤ), ← φ.v939105 hd hq, hnum, φ.v245946]
  have hden : ((q.den : ℤ) : F) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply mul_left_cancel₀ hden
  rw [hmul, Int.cast_natCast, Rat.cast_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

private theorem w257303 [CharZero K] [CharZero F] (hq : ∀ q : ℚ, (q : K) ∈ φ.A)
    {a : K} (ha : a ∈ φ.A) (P : Polynomial ℚ) :
    Polynomial.aeval a P ∈ φ.A ∧ φ.val (Polynomial.aeval a P) = Polynomial.aeval (φ.val a) P := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [φ.v854966 hp.1 hp'.1, hp.2, hp'.2]⟩
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, eq_ratCast]
    exact ⟨mul_mem (hq c) (pow_mem ha n),
      by rw [φ.v939105 (hq c) (pow_mem ha n), w221808 φ c (hq c), φ.v855644 ha]⟩

end Values

section Field

private theorem w260303 {K : Type} [Field K] [CharZero K] {μ : MvPolynomial Unit ℤ}
    (hμ : μ ≠ 0) {t : K} (ht : aeval (fun _ => t) μ = 0) : IsAlgebraic ℚ t := by
  have key : (Polynomial.aeval t).comp (uniqueAlgEquiv ℤ Unit).toAlgHom = aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun _ => by simp
  have w512847 : IsAlgebraic ℤ t := ⟨uniqueAlgEquiv ℤ Unit μ,
    fun h => hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm)), by
    rw [← ht, ← key]; rfl⟩
  exact w512847.extendScalars (IsFractionRing.injective ℤ ℚ)

private theorem w078488 {k K F σ : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Field F] [CharZero F] [Algebra k F] (θ : k) (w : σ → K) (x : σ → F)
    (hspec : w440010 w x) (i : σ) (hx : x i = algebraMap k F θ)
    (halg : IsAlgebraic ℚ (w i)) : Polynomial.aeval (w i) (minpoly ℚ θ) = 0 := by
  have hint : IsIntegral ℚ (w i) := halg.isIntegral
  obtain ⟨b, w774095, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  set w861651 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  have h0 : Polynomial.aeval (w i) w861651 = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ (w i))
  have hw : aeval w (Polynomial.aeval (X i : MvPolynomial σ ℤ) w861651) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, h0]
  have hF : Polynomial.aeval (algebraMap k F θ) w861651 = 0 := by
    have := hspec _ hw
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, hx] at this
  have hQ : Polynomial.aeval (algebraMap k F θ) (minpoly ℚ (w i)) = 0 := by
    have h1 : Polynomial.aeval (algebraMap k F θ) (w861651.map (algebraMap ℤ ℚ)) = 0 := by
      rwa [Polynomial.aeval_map_algebraMap]
    rw [hb] at h1
    have w055743 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero w774095)
    rw [← IsScalarTower.algebraMap_smul ℚ b, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left w055743
  have w965683 : Polynomial.aeval θ (minpoly ℚ (w i)) = 0 := by
    apply (algebraMap k F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hQ
  rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) w965683 (minpoly.monic hint)]
  exact minpoly.aeval ℚ (w i)

private theorem w026673 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {t : K} (ht : Polynomial.aeval t (minpoly ℚ θ) = 0) :
    ∃ ψ : k →ₐ[ℚ] K, ψ θ = t := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : minpoly ℚ pb.gen = minpoly ℚ θ := by simp [pb, IntermediateField.minpoly_gen]
  let e : k ≃ₐ[ℚ] IntermediateField.adjoin ℚ {θ} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)
  have ht' : Polynomial.aeval t (minpoly ℚ pb.gen) = 0 := by rw [hgen]; exact ht
  refine ⟨(pb.lift t ht').comp e.toAlgHom, ?_⟩
  have he : e θ = pb.gen := Subtype.ext rfl
  change pb.lift t ht' (e θ) = t
  rw [he, PowerBasis.lift_gen]

private theorem w554888 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : w991101 T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro w557112
  obtain ⟨v, w573381, w975856⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun w975856 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply w573381
  funext j
  simpa [V, j.2] using congrFun hV j.1

end Field

theorem w564590 {G : ℕ → ℕ} (hG : w767388 G) (w947525 : v074912.v602443 G)
    (hlift : Field.w728494) (hgen : Field.w955944) (htan : Field.w116457)
    (w290885 : Field.w659887 G) {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ v992012 g μ ∧ aeval (fun _ => θ) μ = 0)
    (hr : r + 1 ≤ g) {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ)
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (w192077 : ∀ i, ∃ q, v992012 g q ∧ w809924 θ q = ρ i)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : v992012 g qs) {e : ℕ} (he : e ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    (hz : ∀ i, aeval z (ρ i) = 0) (o : Fin (r + 1)) (ho : z o ≠ 0) (B : Finset (Fin (r + 1)))
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, v992012 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      Nonempty (w870827 G θ ρ μ' qs e z o B (G g)) := by
  classical
  have hnorm : v074912.v047363 G := w947525.norm
  have w468319 : v074912.v961944 G := w947525.v508129
  have w110180 : ∀ b ∈ B, z b / z o ≠ 0 := fun b hb => div_ne_zero ((hB b).1 hb) ho
  obtain ⟨μ', w275561, w835801, w553300, w700477, hcard⟩ := w989361 (B := B) hG hμ qs hq he hr
    (fun l => z l / z o) o (div_self ho) w110180
  refine ⟨μ', w275561, w835801, ?_⟩
  obtain ⟨S⟩ := w681997 (w441508 G) hlift hgen htan w468319 w553300 w700477 hcard
  set x : w421540 r B → F := w034303 θ qs e z o with hx
  have hrel : ∀ i ∉ w005433 (B := B) o, aeval S.w (w363168 μ' qs e o i) = 0 := fun i hi => by
    rw [← S.keep i hi]
    exact S.rel i fun h => hi (S.sub h)
  have w962453 : (w421540.v384309 : w421540 r B) ∉ w005433 (B := B) o := by
    simp [w005433, w421540.v384309, w421540.v724479]
  have w252474 : μ' ≠ 0 := by
    rintro rfl
    exact w554888 w553300
      (Matrix.det_eq_zero_of_row_eq_zero ⟨w421540.v384309, w962453⟩ fun j => by
        simp [w363168, w421540.v384309])
  have w242493 : IsAlgebraic ℚ (S.w w421540.v384309) := w260303 w252474 (by
    simpa [w363168, w421540.v384309, aeval_rename, Function.comp_def] using hrel _ w962453)
  obtain ⟨ψ, hψ⟩ := w026673 (K := S.K) hθ
    (w078488 θ S.w x S.spec w421540.v384309 rfl w242493)
  let _ : Algebra k S.K := ψ.toRingHom.toAlgebra
  have w653527 : algebraMap k S.K θ = S.w w421540.v384309 := hψ
  have hwB : ∀ b : B, S.w (w421540.v724479 b) ≠ 0 := fun b h0 => by
    have := S.spec (X (w421540.v724479 b)) (by simpa using h0)
    simp only [aeval_X] at this
    exact w110180 b b.2 this
  have hquot : ∀ l (b : B),
      S.w (w421540.v687809 l b) = S.w (w421540.v724479 l) / S.w (w421540.v724479 b) := fun l b => by
    have h := hrel (w421540.v687809 l b) (by simp [w005433, w421540.v687809, w421540.v724479])
    simp only [w363168, w421540.v687809, map_sub, map_mul, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (hwB b) h
  have hshift : ∀ l (b : B), S.w (w421540.shift l b) = 1 + S.w (w421540.v687809 l b) := fun l b => by
    have h := hrel (w421540.shift l b) (by simp [w005433, w421540.shift, w421540.v724479])
    simp only [w363168, w421540.shift, w421540.v687809, map_sub, map_one, aeval_X] at h
    simp only [w421540.shift, w421540.v687809]
    linear_combination h
  have w157548 : ∀ b : B,
      S.w (w421540.v589447 b) = aeval S.w (w821796 qs) / S.w (w421540.v724479 b) ^ e := fun b => by
    have h := hrel (w421540.v589447 b) (by simp [w005433, w421540.v589447, w421540.v724479])
    simp only [w363168, w421540.v589447, map_sub, map_mul, map_pow, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (pow_ne_zero _ (hwB b)) h
  have w313712 : S.w (w421540.v724479 o) = 1 := by
    have h := hrel (w421540.v724479 o) (by simp [w005433, w421540.v724479])
    simpa [w363168, w421540.v724479, sub_eq_zero] using h
  have hadj : IntermediateField.adjoin k (Set.range fun l => S.w (w421540.v724479 l)) = ⊤ := by
    set L := IntermediateField.adjoin k (Set.range fun l => S.w (w421540.v724479 l))
    have w721131 : ∀ l, S.w (w421540.v724479 l) ∈ L := fun l =>
      IntermediateField.subset_adjoin k _ ⟨l, rfl⟩
    have w257143 : S.w w421540.v384309 ∈ L := w653527 ▸ L.algebraMap_mem θ
    have hmem : ∀ i, S.w i ∈ L := by
      rintro (⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b)
      · exact w257143
      · exact w721131 l
      · exact (hquot l b).symm ▸ div_mem (w721131 l) (w721131 b)
      · exact (hshift l b).symm ▸ (hquot l b).symm ▸
          add_mem (one_mem L) (div_mem (w721131 l) (w721131 b))
      · refine (w157548 b).symm ▸ div_mem ?_ (pow_mem (w721131 b) e)
        rw [w806740]
        exact eval₂_mem (f := algebraMap ℤ S.K)
          (fun _ _ => by rw [eq_intCast]; exact intCast_mem L _)
          fun o' => by cases o' <;> simp [w257143, w721131]
    have hle : gen S.w ≤ L.restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [S.w306196] at hle
    exact eq_top_iff.mpr fun y _ => (IntermediateField.mem_restrictScalars ℚ).mp (hle trivial)
  let Z : v963597 k r :=
    { K := S.K, algebra := ψ.toRingHom.toAlgebra, ξ := fun l => S.w (w421540.v724479 l), o := o,
      one := w313712, adjoin := hadj, n := S.T.card, D := S.D.reindex S.T.equivFin }
  have hinj : Function.Injective
      fun o' : Option (Fin (r + 1)) => o'.elim (w421540.v384309 : w421540 r B) w421540.v724479 := by
    rintro (_ | a) (_ | a') h <;> simp_all [w421540.v384309, w421540.v724479]
  have w705106 : G^[1 + 3] S.m ≤ w441508 G S.m := hG.w324033 (by norm_num) le_rfl
  have w998102 : G^[12 + 3] S.m ≤ w441508 G S.m := hG.w324033 (by norm_num) le_rfl
  have hgm : g ≤ G^[1 + 1] S.m :=
    (hG.w016201 1 g).trans (S.w400744.trans (hG.w016201 2 S.m))
  have w360900 : ∀ i, aeval Z.ξ (ρ i) = 0 := fun i => by
    obtain ⟨q, hqb, w840748⟩ := w192077 i
    have hζ : aeval x (w821796 q) = 0 := by
      rw [w806740]
      have h1 : aeval (fun l => z l / z o) (ρ i) = 0 := by
        have := (hρ i).v526583 (z o)⁻¹ z
        simp only [hz i, mul_zero] at this
        simpa [div_eq_inv_mul] using this
      rw [← w840748, w904455 θ q (fun l => z l / z o)] at h1
      exact h1
    have w485161 := S.v754373 hG 1 w705106 hnorm w468319 hgen hcard (w821796 q)
      ((hqb.rename _).mono hgm) hζ
    rw [w806740] at w485161
    change aeval (fun l => S.w (w421540.v724479 l)) (ρ i) = 0
    rw [← w840748, w904455 θ q (fun l => S.w (w421540.v724479 l)), w653527]
    exact w485161
  have w240673 : ∀ 𝒢 : Finset Z.K, Field.w133511 (G^[12] S.m) (fun t : S.T => S.w t) 𝒢 →
      ∃ φ : w439130.V.v294081 Z.K F, Z.w794513 𝒢 z φ ∧ ∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i := by
    intro 𝒢 h𝒢
    obtain ⟨φ, w051176, w056385, w556976⟩ :=
      S.v950857 hG 12 (by norm_num) w998102 hnorm w468319 hgen w290885 hcard 𝒢 h𝒢
    refine ⟨φ, ⟨ho, w051176, fun l => w056385 (w421540.v724479 l), fun c => ?_⟩, w056385⟩
    have htop : Algebra.adjoin ℚ {θ} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ)).mp hθ
    obtain ⟨P, rfl⟩ : ∃ P : Polynomial ℚ, Polynomial.aeval θ P = c := by
      have hc : c ∈ Algebra.adjoin ℚ {θ} := htop ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
      exact (AlgHom.mem_range _).mp hc
    have w524576 :
        algebraMap k Z.K (Polynomial.aeval θ P) = Polynomial.aeval (S.w w421540.v384309) P := by
      rw [← hψ]
      exact (Polynomial.aeval_algHom_apply ψ θ P).symm
    rw [w524576, ← Polynomial.aeval_algebraMap_apply]
    obtain ⟨w211035, w212091⟩ := w056385 w421540.v384309
    obtain ⟨w239323, w403388⟩ := w257303 φ w556976 w211035 P
    exact ⟨w239323, w403388.trans (by rw [w212091]; rfl)⟩
  exact ⟨⟨Z, rfl, S.T, S.ρ, S.m, S.le, S.w400744, S.sub, S.keep, S.etale, S.bounded,
    S.w958032, S.w, fun l => rfl, w653527.symm, S.spec, S.rel, S.indep, S.T.equivFin.symm,
    fun s t => by
      simp only [Z, Basis.reindex_apply]
      rw [S.dual]
      simp [(Equiv.injective _).eq_iff], S.size, w360900, w240673⟩⟩

end w618655

end w387988.w607049
