module
public import P.M48503
public import P.M04444
public import P.M26876
public import P.M04124
import P.M56140
import P.M16151

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w301977

private theorem w492470 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

theorem w831964 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) :
    AlgebraicIndependent F (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) := IsFractionRing.injective _ _
  rw [algebraicIndependent_iff]
  intro P hP
  have w428092 : aeval (fun t : T => algebraMap _ K (w t)) P = algebraMap _ K (aeval (fun t : T => w t) P) :=
    (w492470 (algebraMap _ K) (fun r => (IsScalarTower.algebraMap_apply F _ K r).symm) _ P).symm
  rw [w428092, map_eq_zero_iff _ hinj] at hP
  simp only [w738511] at hP
  set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with w880091
  have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
      aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
    rw [w880091, w492470 _ (fun r => by simp [MvPowerSeries.algebraMap_apply])]
    refine congrArg (fun g => aeval g P) (funext fun t => ?_)
    simp [MvPowerSeries.algebraMap_apply]
  rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
  have hshift := w492470 (R := F)
    (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
    (fun r => by simp) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
  rw [← w880091, hQ, map_zero] at hshift
  simpa using hshift.symm

theorem w592472 {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : w854558 g y x) :
    IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
  obtain ⟨H, w152520, -, hH⟩ := hx
  refine not_not.mp fun h => w152520 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

private theorem w262538 (w : ℕ → ℕ) (j m : ℕ) :
    m ≤ (w607049.w618655.w762873 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

theorem w188650 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b)

theorem w660243 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (w188650 hG b)

theorem w036028 {G : ℕ → ℕ} (hG : w767388 G) (j b : ℕ) :
    (w607049.w618655.w762873 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] b ≤ G^[54 * j] b := by
  have w759487 := w660243 hG
  have w462571 : ∀ b, (b + 1) ^ (b + 1) ≤ G b := fun b =>
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))) (hG.2 b)
  have hS : ∀ n b, G (G^[n] b) = G^[n + 1] b := fun n b => (Function.iterate_succ_apply' G n b).symm
  have w764905 : ∀ M, w607049.w618655.w762873 (fun M => G (max (G^[51] M) (G (G^[51] M)))) M ≤
      G^[54] M := by
    intro M
    have hw : G (max (G^[51] M) (G (G^[51] M))) = G^[53] M := by
      rw [max_eq_right (w759487 _), hS, hS]
    simp only [w607049.w618655.w762873, w607049.w618655.w502727, hw]
    refine max_le (Function.id_le_iterate_of_id_le w759487 54 M) ?_
    exact (w462571 _).trans (hS 53 M).le
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show 54 * (j + 1) = 54 + 54 * j by ring, Function.iterate_add_apply]
    exact (w764905 _).trans ((hG.1.iterate 54) ih)

theorem w323406 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    G^[50] (G ((w607049.w618655.w762873 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1))) ≤
      G' g := by
  have hG := w513829.1
  have w759487 := w660243 hG
  have w605446 : w126701 G g ≤ G' g := by simpa using w513829.2 g
  refine le_trans ?_ w605446
  have hmono := fun n => hG.1.iterate n
  have w725415 : 52 + 54 * j ≤ G^[99] g := by
    have hy : g + 2 ≤ G g := w188650 hG g
    have h4 : (G g + 2) ^ 4 ≤ G (G g) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 (G g))
    have w008945 : 64 ≤ (G g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ G g + 2 by omega) 3)
    have he : (G g + 2) ^ 4 = (G g + 2) ^ 3 * (G g + 2) := pow_succ _ _
    have w832365 : G^[2] g ≤ G^[99] g := Function.monotone_iterate_of_id_le w759487 (by norm_num : 2 ≤ 99) g
    have h2 : G^[2] g = G (G g) := rfl
    have hm := Nat.mul_le_mul_right (G g + 2) w008945
    nlinarith
  calc G^[50] (G ((w607049.w618655.w762873 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)))
      = G^[51] ((w607049.w618655.w762873 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)) :=
        (Function.iterate_succ_apply G 50 _).symm
    _ ≤ G^[51] (G^[54 * j] (g + 1)) := hmono 51 (w036028 hG j _)
    _ ≤ G^[51] (G^[54 * j] (G g)) := hmono 51 (hmono _ (le_trans (by omega) (w188650 hG g)))
    _ = G^[51 + 54 * j + 1] g := by rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le w759487 (by omega) g

theorem w713925 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (v : σ → A) (q : MvPolynomial σ R) :
    aeval (fun i => f (v i)) q = 0 ↔ aeval v q = 0 := by
  rw [← comp_aeval_apply, map_eq_zero_iff f hf]

theorem w014352 {σ E B : Type*} [CommRing E] [CommRing B] [Algebra E B] (v : σ → B)
    (f : MvPolynomial σ ℤ) : aeval v (map (algebraMap ℤ E) f) = aeval v f :=
  aeval_map_algebraMap E v f

theorem w124625 {σ B : Type*} [CommRing B] (P Q : Algebra ℤ B) (v : σ → B) (f : MvPolynomial σ ℤ) :
    @aeval ℤ B σ _ _ P v f = @aeval ℤ B σ _ _ Q v f := by
  have : P = Q := Algebra.algebra_ext P Q fun r =>
    (eq_intCast (@algebraMap ℤ B _ _ P) r).trans (eq_intCast (@algebraMap ℤ B _ _ Q) r).symm
  subst this
  rfl

def w181472 (E : Type) {K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K) :
    ι → AlgebraicClosure (IntermediateField.adjoin E (Set.range w)) :=
  fun l => IsScalarTower.toAlgHom E (IntermediateField.adjoin E (Set.range w))
    (AlgebraicClosure (IntermediateField.adjoin E (Set.range w)))
    ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem w689584 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (q : MvPolynomial ι E) : aeval (w181472 E w) q = 0 ↔ aeval w q = 0 := by
  let L := IntermediateField.adjoin E (Set.range w)
  let w234013 : ι → L := fun l => ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  exact (w713925 (IsScalarTower.toAlgHom E L (AlgebraicClosure L)) (algebraMap L _).injective w234013 q).trans
    (w713925 L.val Subtype.val_injective w234013 q).symm

theorem w296576 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (T : Finset ι) (hind : AlgebraicIndependent E fun t : T => w181472 E w t)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => w181472 E w t)) (w181472 E w l)) :
    IsTranscendenceBasis E fun t : T => w181472 E w t := by
  let L := IntermediateField.adjoin E (Set.range w)
  let Ω := AlgebraicClosure L
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨hind, ?_⟩
  set w409063 := IntermediateField.adjoin E (Set.range fun t : T => w181472 E w t)
  have w527081 : ∀ l, IsIntegral w409063 (w181472 E w l) := fun l =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (halg l)).isIntegral
  set N := IntermediateField.adjoin w409063 (Set.range (w181472 E w))
  haveI hN : Algebra.IsAlgebraic w409063 N :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨l, rfl⟩; exact w527081 l)
  have hψ : ∀ y : L, algebraMap L Ω y ∈ N := by
    rintro ⟨y, hy⟩
    refine IntermediateField.adjoin_induction (F := E) (s := Set.range w)
      (p := fun y hy => algebraMap L Ω ⟨y, hy⟩ ∈ N) ?_ ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    · intro r
      show algebraMap L Ω (algebraMap E L r) ∈ N
      rw [← IsScalarTower.algebraMap_apply]
      exact N.algebraMap_mem ⟨algebraMap E Ω r, w409063.algebraMap_mem r⟩
    · intro y z hy hz h1 h2
      have e : (⟨y + z, add_mem hy hz⟩ : L) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]
      exact add_mem h1 h2
    · intro y hy h1
      have e : (⟨y⁻¹, inv_mem hy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem h1
    · intro y z hy hz h1 h2
      have e : (⟨y * z, mul_mem hy hz⟩ : L) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]
      exact mul_mem h1 h2
  have w659519 : ∀ z : Ω, IsAlgebraic N z := by
    intro z
    letI : Algebra L N := ((algebraMap L Ω).codRestrict N hψ).toAlgebra
    haveI : IsScalarTower L N Ω := IsScalarTower.of_algebraMap_eq fun y => rfl
    exact (Algebra.IsAlgebraic.isAlgebraic (R := L) z).extendScalars (RingHom.injective _)
  haveI : Algebra.IsAlgebraic N Ω := ⟨w659519⟩
  exact Algebra.IsAlgebraic.trans w409063 N Ω

end w301977

theorem w408763 : w339140 := by
  classical
  intro G G' w513829 hT g ι E _ _ _ x hcard
  have hG : w767388 G := w513829.1
  have hL : v074912.v602443 G := hT.1
  have w936943 : Field.w955944 := hT.2.1
  have w319823 : w991101 (Finset.univ : Finset ι) (fun _ => (0 : MvPolynomial ι ℤ)) x :=
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v w573381 _ => funext fun l => w573381 l (Finset.mem_univ l)⟩
  obtain ⟨j, T, ρ, hj, -, hxs, hbs, -, hex⟩ :=
    w607049.w618655.w192549 (m₀ := g + 1) w319823
      (fun i hi => absurd (Finset.mem_univ i) hi) (fun M => G (max (G^[51] M) (G (G^[51] M))))
  set M := (w607049.w618655.w762873 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)
  have w998494 : g + 1 ≤ M := w301977.w262538 _ _ _
  have w654637 : Fintype.card ι ≤ M := hcard.trans w998494
  have w209814 : M ≤ G^[51] M := Function.id_le_iterate_of_id_le (w301977.w660243 hG) _ _
  have hjc : j ≤ g + 1 := hj.trans ((Finset.card_le_univ _).trans hcard)
  obtain ⟨b, w055743, w108647, hb⟩ := w607049.w499480 T ρ x hxs
  let K := FractionRing (MvPowerSeries T E)
  let w' : ι → K := fun l => algebraMap _ K (b l)
  have w639341 : AlgebraicIndependent E (fun t : T => w' t) :=
    w301977.w831964 T x b w108647
  let Ω := AlgebraicClosure (IntermediateField.adjoin E (Set.range w'))
  let W : ι → Ω := w301977.w181472 E w'
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have w036682 : ∀ q : MvPolynomial ι E, aeval W q = 0 ↔ aeval b q = 0 := fun q =>
    (w301977.w689584 w' q).trans
      (w301977.w713925 (IsScalarTower.toAlgHom E (MvPowerSeries T E) K)
        (IsFractionRing.injective (MvPowerSeries T E) K) b q)
  have w418484 : w309589 E W x := by
    intro q hq
    have h := w301977.w492470 (R := E)
      (MvPowerSeries.constantCoeff : MvPowerSeries T E →+* E) (fun r => by simp [MvPowerSeries.algebraMap_apply]) b q
    rw [(w036682 q).1 hq, map_zero, show (fun s => MvPowerSeries.constantCoeff (b s)) = x from funext w055743] at h
    exact h.symm
  have hspec : w440010 W x := by
    intro f hf
    have h := w418484 (map (algebraMap ℤ E) f) ((w301977.w014352 W f).trans hf)
    rwa [w301977.w014352] at h
  have w309702 := fun i (hi : i ∉ T) => (w301977.w014352 W (ρ i)).symm.trans
    ((w036682 _).2 ((w301977.w014352 b (ρ i)).trans
      ((w301977.w124625 _ _ b (ρ i)).trans (hb i hi))))
  have w269058 : AlgebraicIndependent E (fun t : T => W t) := by
    let L := IntermediateField.adjoin E (Set.range w')
    have hL' : AlgebraicIndependent E
        (fun t : T => (⟨w' t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val w639341
    exact hL'.map' (f := IsScalarTower.toAlgHom E L Ω) (algebraMap L Ω).injective
  have w647452 : AlgebraicIndependent ℚ (fun t : T => W t) := w269058.restrictScalars (algebraMap ℚ E).injective
  have w546369 := w936943 ι Ω E T ρ W x hspec w309702 hxs
  have hsize : ∀ l, w854558 (G M) (fun t : T => W t) (W l) := hL.v508129 M ι Ω T ρ W w654637 hbs w546369
  refine ⟨G M, Ω, inferInstance, inferInstance, inferInstance, W, T, ?_, ?_, w418484, ?_, hsize, ?_⟩
  · exact le_trans (by omega) (w998494.trans (w301977.w660243 hG M))
  · exact w301977.w323406 w513829 g j hjc
  · exact w301977.w296576 w' T w269058 fun l =>
      w301977.w592472 w269058 (hsize l)
  · intro h hh w713276
    exact w607049.w618655.w382034 hL.norm hL.v508129 w936943 hxs
      (fun i hi => (hbs i hi).mono w209814) (w654637.trans w209814) W hspec w309702 w647452 hex h hh w713276

end w387988.w430892
