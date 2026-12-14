import P.M13224
import P.M84336
import P.M66426

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial NumberField
open E (w870640)
open w692049 (w962158)
open W (w039537)
open w926680 (w871141)
theorem w323496 (hO : w209888.w214240) (hE : w745613) (hA : w078328) : w399838.v683949.w795634 := by
  rintro hC D R₀ w608293 w563522 w774495 _ w797214 ⟨w908345, _, hT⟩ ⟨w229224, _, hR⟩ hf
  have fx : ∀ (F : w870640) [FiniteDimensional ℚ F] z, (∀ σ : w509195, w822690 F σ (.refl ℂ) → σ z = z) → z ∈ F := fun _ _ _ => w777801.w130735
  obtain ⟨q₀, _, q0, hC⟩ : ∃ q ≤ w399838.A 4 R₀, w399838.w693945.w236842 (fun h : w209888.w266558 => h D.n) q := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, hC D.n⟩
  obtain ⟨⟨w930378, _, hD⟩, w010438, w635617, hB⟩ := hf ((D.n + q₀ + 1) ^ (D.n + q₀ + 1)) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  replace w774495 : w399838.w524132 w608293 := le_trans w774495 w797214
  refine ⟨w010438, w635617, (((w908345 + 2) * w229224 + 2) * w930378 + 2) * w010438 + ((w908345 + 2) * w229224 + (((w908345 + 2) * w229224 + 2) * w930378 + 2) * w010438) + 1, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun y U B am w807418 w382937 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am w807418 w382937
  obtain ⟨R, q, hq, w022064, dg, w398963⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := w454833 (minpoly.ne_zero_of_finite ℚ δ) q0 w398963
  obtain ⟨M, w717726⟩ : ∃ M : w870640, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, w459056, hS⟩, fd, rk, cm⟩ := w397363 (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) w022064.pt.2.1 r2 w717726
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have w805999 : ζ ∈ M := w717726 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have w807300 (j) : w650035 M (R.π j) := fun a c => w717726 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((w022064.pr j).2.2.1 a c)
  have w065344 := hζ.ne_zero q0.ne'
  have w837205 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, w951723, mF⟩ : ∃ F : w870640, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ w840385, inf_le_left, fun _ => Iff.rfl⟩
  have w382447 {A : w427199 D.n ℂ} (p : w650035 M A) (r : A.map (starRingAut : w509195) = A) : w650035 F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion w951723).toLinearMap (IntermediateField.inclusion w951723).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : w509195) = R.π (R.w571971 j) := (w022064.pr j).2.2.2.2.1
  have w591753 : v015092 𝔱 ≤ v015092 U := Submodule.span_mono (Set.image_mono le)
  have w582664 {a} (m : a ∈ v015092 U) := w238996 R (fun s p => w623076 am.2.1 s (w591753 p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => w563522.1 (w296646 Complex.ofRealHom (((w581521.L.w128633 D.mem
    (w231635 fun a => ((R.w648953 _ (w395087 R le_rfl e.elim)).1 _ (w395087 R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (v098781 _).symm))
  obtain ⟨ε, hε, e1, e2, w694113⟩ := w331089 R D.mem i
  have w059865 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := w231635 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have w033666 (σ : w509195) (g : w822690 F σ (.refl ℂ)) : ε * ε.map σ = ε := (w694113 _ (w543918 σ hε) 1 (by
    have p : (R.π i + R.π (R.w571971 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.w314679 i).2.1, (R.w314679 i).2.2.1 _ fun e => by have := w137249 R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.w571971 i)).map σ = R.π i + R.π (R.w571971 i) := w548210 (w382447 (A := R.π i + R.π (R.w571971 i)) (fun a c => add_mem (w807300 _ a c) (w807300 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, w770393 R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← v817012, mul_add, w059865 e1, w059865 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (w951723 m) σ).1, by
      rw [← (cm z (w951723 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion w951723).toLinearMap) (IntermediateField.inclusion w951723).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← w033666 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, v817012, w489005, w848276 D (w543918 σ hε) hε, w033666 σ g,
        w033666 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (w033666 _ w396956)
    (fun z => (R.w314679 i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (w992724 R (fun s _ => c s) i).2.imp (w694113 ω c)
  have w733844 {A : w427199 D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ v015092 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : w789840 q A := fun a c => by
    rw [w262097 R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (w302712 (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((w837205 _).sub isIntegral_one).mul ((w022064.pr j).2.1 a c)
  have : ∀ j, ∃ A : w476069 D₁.n, (D₁.Hom D₁ A.1 ∧ w962158 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ w622489 ℚ b.ι *ᵥ a = w622489 ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ w622489 ℚ b.ι *ᵥ a = w622489 ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ v015092 U) := fun j => by
    obtain ⟨ν, n1, w570428⟩ : ∃ ν, (R.z j ∉ v015092 U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ v015092 U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ v015092 U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (w318323 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (w623076 am.2.1)
          (fun k m => (w582664 (w210872 starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← v481252, (R.w314679 k).2.1, ← v098781 (starRingAut : w509195)]; exact mt (w296646 _) (R.w314679 k).1
    obtain ⟨t, g, t1, t2⟩ := w758990 R ν w065344
    have w410407 : ∀ s ∈ v015092 U, t.1 *ᵥ s = s := fun s m => w395087 R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (w582664 m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (w570428 k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [w262097 R t1 t2]
      refine w382447 (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem w805999 _) (one_mem _)) (w807300 k a c)
      · rw [Matrix.map_add _ (map_add _), v881710]
        refine congrArg _ ((map_sum (starRingAut : w509195).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (w770393 R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, w137249, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ v015092 U, w871141 A.1 *ᵥ w871141 (w622489 ℚ b.ι) *ᵥ s = w871141 (w622489 ℚ b.ι) *ᵥ s := fun s m => w374538 b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, w828903, ← v817012, ← (w306240.1 g).2 _ hε, ← w454989 σ s, ← v481252, ← v481252,
        ← mulVec_mulVec, w410407 _ (w210872 σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ w039537 C w = w871141 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (v481252 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have w362432 := b.w910061.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, w362432, ?_⟩)).2.2, w922456 b u w022064.pt.2.1 (w733844 t1 t2)
      (w733844 (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => w282474.1 (inv_mem (w282474.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => w296646 (Rat.castHom ℂ) (by rw [v481252, v481252]; exact fU _ (w901414.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [w296646 Complex.ofRealHom (x := w039537 A.1 (w039537 _ y)) (y := w039537 _ y) (by
        rw [rc, rc]
        exact fU _ (w581521.L.w101330.2 fun φ => w581521.L.w990276.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ w065344), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * w871141 (w622489 ℚ b.ι) = ε := w828903 b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [v481252] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (w992724 R (fun s m => by rw [(w306240.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have w910061 := b.w910061.2.2.1
  have h1 := w857491 le_rfl hq
  have w279962 := b.w910061.2.1
  refine ⟨D₁, w622489 ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.w910061.1, n1, ⟨w910061.1.imp fun _ p => ⟨p.1, p.2.1.trans w279962, p.2.2⟩, w910061.2⟩,
    w144581 h1 (w857491 (w857491 h1 (hD M F S q rk w459056 w951723 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => w901414.1 ?_⟩,
    w784756 b hE hA hε⟩
  have m := w395087 R w591753 fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := w978337 w910061.2.1
  refine w395087 R w591753 fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← v881710 (Rat.castHom ℂ), ← hI, v817012, ← mulVec_mulVec]
  refine (congrArg _ (w374538 b fun σ => ?_)).trans (mulVec_zero _)
  have := (w582664 (w210872 σ m) j).resolve_right n
  rw [v481252, mulVec_mulVec, ← (w992724 R (fun s _ => w543918 σ hε s) j).1, ← w828903 b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end w581521.w608183.w421579
namespace w581521.w209888.w795441
open Matrix w581521.Z.v080436 w771673
open w581521.w234091 (w912113 w303234)
open w581521.w964983.P (w963817 v834731)
open w581521.H (v481252)
open W (w039537)
open w810138.F (w357546)
theorem w386522 (cn : w964983.w731612) (ch : v783488.w832119) (w925231 : w006228) (al : w655437) (w303567 : w810138.F.w513889) (p2 : w810138.F.w260135) (re : w321748) (w007793 : w584708) (S : w911996) :
    w399838.v683949.w238320 S := by
  rintro D n w608293 cr w774495 w152121 _ ⟨c₁, _, ta⟩ ⟨c₂, _, r, z, w456816⟩
  have w233073 : W.v699051 D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.w996675.1
  obtain ⟨w₀, E₀, -⟩ := (w456816 D 1 ((w825663 D.L ℤ).det.natAbs + 3) 3 w233073 (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (w129485 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  have w636196 : ((w825663 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ ≤ w399838.A 9 w608293 := by
    have := w399838.w693945.w957665 w774495 w152121
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  generalize ((w825663 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀ w636196
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.v426578 D ^ 2, by
    have := (le_self_add.trans E₀.pos.2.2.2.2).trans w636196
    have := w152121.1
    have := (w399838.v683949.B.w221502 D).trans this
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun y U B M₀ a d w382937 m0 w894543 => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, w910061, sz, w314287, ht, hU, ex⟩ := ta y U B a d w382937
  obtain rfl : U = v024928 ι τ := Submodule.ext fun v => (hU v).trans w308428.symm
  obtain ⟨w, E, -⟩ := (w456816 D₁ ι (X + 3) 3 s₁ (by omega) ⟨w910061.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, w910061.2.1, w910061.2.2.1, w910061.2.2.2.1,
    w910061.2.2.2.2.1.trans (by push_cast; omega), w910061.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, w271445, re⟩ := re D D₁ ι X X w233073 s₁ w910061
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have w654583 : 3 ∣ M := hM ▸ w894543.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := w925231 D M M0 w654583
  obtain ⟨K, G⟩ := w161120 b
  have A := al D M _ θ 𝒯 M0 w654583 b
  have I := fun j => w971319 (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.w499190 M, ∃ β ∈ D₁.w499190 3, τ j * w430843 γ = w430843 β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := w358394 (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (w751940 g)
    obtain ⟨β, w747348, w583709⟩ := w728312 (w846888 (w846888 (I j) (w287438 g)) (w886663 (I j))) s1 s2
    exact ⟨β, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 (I j))]⟩
  obtain ⟨T, u, v⟩ := w848087 I l cn c E w654583
  have im := w910061.2.2.2.1
  have up : ∀ β ∈ D.w499190 M, ∃ β₁ ∈ D₁.w499190 3, (∀ x, w039537 ι (v089970 β x) = v089970 β₁ (w039537 ι x)) ∧ ∀ j, ∃ ε ∈ D₁.w499190 3, ∀ x,
      v481252 D₁ (τ j) (v089970 β₁ x) = v089970 ε (v481252 D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 w654583 β g
    refine ⟨β₁, w912113 w654583 p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← w442933, ← w442933]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.w932100 _ _).symm.trans ((congrArg w343542 q).trans (L.w932100 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← w442933, ← w442933, ← w873907, t.2, w873907]
  have h := w700208.1 a.2.2
  have ws := (w384715 w910061.2.2.1 I a.1 (im y a.1) h).2
  have w622489 : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (w039537 ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ w039537 ι x ∈ w381933 τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (w271445 x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨w964983.P.w350410, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
  rw [show w059429 (D.w499190 M) (D.v460018 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact w308752 g n.1)
    fun y n => w884074 ⟨n, L.w889875⟩] at t1 t2
  replace t2 : w810138.F.dim D.X (w357546 θ) D.X = W.v426578 D := by rw [t2, w063846.w457948, inf_eq_right.2 fun _ _ => L.w889875]; rfl
  obtain ⟨-, -, -, w579066, wd⟩ := E.pos
  refine fun k => w322209 (w007793 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (w912113 w654583) _ (w912113 w654583) (ex M M0 w654583) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (w618240 (w912113 ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.w115923 a)).2,
      ⟨(A _ _ (L.w115923 a)).1, ?_⟩, fun W ⟨w785121, le⟩ ge => ?_⟩, w884074 m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.w030417 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, w618240 (w912113 w654583) (E₀.w357546 a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (w622489 _).2 ⟨w308752 g n.1, im _ (w308752 g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, w963817, w303234]⟩
  · haveI : Countable (w427199 D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (w473129 D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := w361913 w303567 p2 b.model w785121 ((Set.to_countable {γ : Fin s → w473129 D₁.n | (∀ j, γ j ∈ D₁.w499190 3) ∧
        ∃ y ∈ D.X, ∀ j, v481252 D₁ (w430843 (γ j) * τ j) (w039537 ι y) = w039537 ι y}).image fun γ => w059429 (D.w499190 M)
          {y ∈ D.X | ∀ j, v481252 D₁ (w430843 (γ j) * τ j) (w039537 ι y) = w039537 ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := w384715 w910061.2.2.1 (fun j => w846888 (w287438 (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.w115923 p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (w622489 y).1 (le n)
      choose γ g e using q
      have : ∀ j, v481252 D₁ (w430843 (γ j)⁻¹ * τ j) (w039537 ι y) = w039537 ι y := fun j => by rw [w873907, e, w442933, w303234]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, w884074 ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (w884074 (w250030 a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨w308752 u n'.1, fun j => ?_⟩, by rw [w963817, w303234]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, v481252 D₁ (w430843 (γ j) * τ j) y = y → v089970 (β₁ * γ j) (v481252 D₁ (τ j) y) = v089970 β₁ y := fun y a => by
      rw [w963817, ← w442933 (γ j), ← w873907, a]
    rw [q, t2, w403989 t1 (mul_mem p (g j)) (w430380 (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have w501625 : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]
end w581521.w209888.w795441
