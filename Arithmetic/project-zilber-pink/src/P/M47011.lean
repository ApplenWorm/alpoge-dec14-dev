import P.M34713
import P.M96349
import P.M20128
import P.M57056
import P.M32737

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224.I (w328365 w703009 w530787 w018520 w995734 w242273 w953189 w100780 size w473073)
open w810138.w468798 (w273579 w634623)
open w810138.w250134 (w745613 v939105 v855644 w427006 w921950 v767216 w713358)
attribute [local irreducible] w399838.A
def w769994 {D : w063846} (C : D.v410370) (ζ : ℂ) (m n : ℕ) := w399838.w693945.w236842 fun h : w696546 ∧ w182391 C ζ ∧ w988602 C => h.1 D C ζ h.2.1 m n h.2.2
def w488725 {D : w063846} (C : D.v410370) (ζ : ℂ) (m n : ℕ) := w399838.w693945.w236842 fun h : w837616 ∧ w182391 C ζ ∧ w988602 C => h.1 D C ζ h.2.1 m n h.2.2
theorem w404558 {σ : Type} (i : σ) {P : Polynomial ℤ} {R : ℕ} (d : P.natDegree ≤ R) (c : ∀ i, |P.coeff i| ≤ R) :
    w418758 (P.aeval (X i : MvPolynomial σ ℤ)) (2 * R) (2 ^ (2 * R)) := fun t ρ r h => by
  rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  refine (norm_sum_le_of_le _ (n := fun _ => R * ρ ^ (2 * R)) fun j m => ?_).trans ?_
  · rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast c j) ((pow_le_pow_left₀ (norm_nonneg _) (h i) j).trans
      (pow_le_pow_right₀ r (by have := Finset.mem_range.1 m; omega))) (by positivity) (by positivity)
  · have := @Nat.lt_two_pow_self R
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (R + 1) * R ≤ 2 ^ (2 * R) by rw [two_mul, pow_add]; exact Nat.mul_le_mul this this.le)) (by positivity)
theorem w913810 (n : ℕ) : Nat.card (Bool → w427199 n (ZMod 4))ˣ ≤ ((4 ^ n) ^ n) ^ 2 :=
  (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    rw [Nat.card_fun, Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun]; simp)
theorem w277025 {w608293 : ℕ} (w589918 : v783488.w832119) (ub : v783488.w803620) (c0 : w810138.w468798.v458626) (w032096 : v783488.w950737) (c2 : v783488.w817818) (p1 : w810138.w250134.w047994) (w541791 : w745613)
    (re : w810138.w527224.w731722) (w228561 : w810138.w527224.w682842) (op : w810138.w527224.w971083) {D : w063846} {C : D.v410370} {ζ : ℂ} (w684624 : w399838.H.w290879 w608293 C ζ) (m n : ℕ) (w747348 : m ≤ w608293) (w583709 : n ≤ w608293) :
    ∃ c ≤ w399838.A 14 w608293, w769994 C ζ m n c := by
  classical
  have w774495 := w684624.w833574.w641148
  have w882505 := w684624.w882505
  have q0 : w608293 ≤ w608293 := le_rfl
  have w010739 := w684624.w833574.sz.1
  choose 𝓔 w465394 w926895 using w684624.eqn
  obtain ⟨P, w047994, w544874, w719490, w260135⟩ := w684624.w684624.2.2.1
  obtain ⟨w229224, w735801, R⟩ := w399838.H.w220504 (re m w608293 w774495 w747348)
  obtain ⟨c, qc, Eq⟩ := w399838.H.w220504 (w228561 n m w608293 w774495 w583709 w747348)
  obtain ⟨k, w770129, hk⟩ : ∃ k ≤ w399838.A 1 w608293, ∀ b ≥ k, w418758 (P.aeval (.X none : MvPolynomial (Option (Fin (C.r 3))) ℤ)) b (2 ^ b) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, w418758 f b (2 ^ b) := ⟨2 * w608293, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun b h => ⟨w299695.w172116 (w404558 _ w544874 w719490) h, fun c₀ f m => w299695.w172116 (w465394 c₀ f m) (by omega)⟩⟩
  obtain ⟨ch, hc⟩ := w589918 D
  obtain ⟨a₀, ρ, w418446, w193074, w583643, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → w427199 D.n (ZMod 4))ˣ = K
  have w489474 : K ≤ w399838.A 3 w608293 := (eK ▸ Nat.card_eq_fintype_card.ge.trans (w913810 D.n)).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * w229224), by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun L _ _ _ I T ξ x S X Z ev N dt w512847 => ?_⟩
  clear w489474 w770129 qc w735801 w010739 q0 w747348 w583709 w544874
  have w838305 := dt.two
  have w097175 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * w229224) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := w018520 dt.mod
  obtain ⟨w223984, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self w838305).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (w838305.trans xl) xl
    (pow_mul X _ w229224 ▸ (w097175 (by omega)).trans w512847) _ (w100780 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, w087246, w105579, w358612, w862949, w343697, w330112⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le w838305 fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      w242273 dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have w972207 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have w622047 := fun Y (h : X ^ (c + 1) ≤ Y) => ((w418758.X 0).mul w105579).mono (w972207.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := v072991 w541791 op dt.mod (Q := Q) (fun φ i => w343697 φ i _ (by
    simp [v939105 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ w223984 ((e S).trans (dt.loc.1 ▸ w260135)))
      rw [w921950 φ a1, e, v767216] at this
      exact Polynomial.mem_rootSet.2 ⟨w047994, this⟩
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, w780697, w991243, u4, -⟩ := ub D ch 3 a₀ ρ w418446 w193074 h₁ h₂ w583643 _ _ _ three_pos (v381367 C) T₀ t1 _
    (Finset.subset_insert I.c₀ T₀) _ (Finset.mem_insert_self _ _)
  have n0 : ∀ p ∈ w703009 T ξ, eval p.1 (w965520 (v132272 J)) ≠ 0 → ∀ j, ∏ c ∈ T₀, p.2 (I.u j c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j
    obtain ⟨G, -, e⟩ := dt.div
    rw [h1, w473073, map_mul, aeval_X, e, v939105 φ (a1 _) (w713358 _ a1 G)] at h
    have := pow_ne_zero A (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    rw [← v855644 φ (a1 _), ← t2 j, v939105 φ (a1 _) (prod_mem fun _ _ => a1 _), w427006 φ _ fun _ _ => a1 _] at this
    simpa only [h2] using right_ne_zero_of_mul this
  have om : ∀ y ∈ D.X, C.θ 3 y I.c₀ ≠ 0 → ∀ u, v343061 (C.θ 3) I.c₀ y = u → ∏ c ∈ T₀, u c ≠ 0 → ∏ c ∈ insert I.c₀ T₀, u c ≠ 0 ∧
      ch.cd y ∈ U.Ω ∧ U.x (ch.cd y) = fun o => o.elim (∏ c ∈ insert I.c₀ T₀, u c)⁻¹ u := by
    rintro y h h0 _ rfl e
    have z : ∀ c ∈ insert I.c₀ T₀, C.θ 3 y c ≠ 0 := (Finset.forall_mem_insert _ _ _).2
      ⟨h0, fun c a => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 e c a)⟩
    refine ⟨Finset.prod_ne_zero_iff.2 fun c a => div_ne_zero (z c a) h0, w780697.ge ⟨(ch.bij.2 y h).1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (ch.bij.2 y h).2.1]; exact ⟨h, Finset.prod_ne_zero_iff.2 z⟩
    refine (congrFun w991243 _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [w228282.w468798.w719675, v343061, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (w364621 fun i => val ev (T i), S) ∈ w703009 T ξ := ⟨ev, rfl, fun i => (dt.mod.w362701 i).symm⟩
  have p1' : eval (w364621 fun i => val ev (T i)) (w965520 (v132272 J)) ≠ 0 := fun h => w087246 (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (w622047 Z ((w097175 (by omega)).trans w512847)) ((w473073 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.w499190 3 →* w427199 D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.w499190 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, w731638, w969539, w120277, w393090⟩ := w197412 c0 w032096 c2 b U u1 u4 (φ.compLeft Bool).toHomUnits w358612 w862949
    (fun s j o => o.elim (∏ c ∈ insert I.c₀ T₀, s (I.u j c))⁻¹ fun c => s (I.u j c)) (fun p hp h j => by
      have w464246 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      obtain ⟨y, h1, h2, h3⟩ := (w926895 I.c₀ (fun c => p.2 (I.u j c)) ⟨T₀, t1, n0 p hp.2 h j⟩).1 fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (I.u j) f (y2 _ f hf) (by
          rw [aeval_rename, ← (w926895 I.c₀ _ ⟨T₀, t1, n0 _ p0 p1' j⟩).2 ⟨_, (dt.loc.2 j).1, (dt.loc.2 j).2.1,
            (funext (dt.loc.2 j).2.2).symm⟩ f hf, ← dt.loc.1]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [w921950 φ a1, ← funext h2, v767216, aeval_rename] at this
        rw [← this, ← dt.loc.1, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)
      have := om y h1 h2 _ h3 (n0 p hp.2 h j)
      exact ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => w464246 _).fun_inv this.1) fun c => w464246 _,
        _, this.2⟩) (p := (_, fun q => ch.cd (x q.1) q.2, S)) p1' ⟨rfl, p0⟩ fun j => (om _ (dt.loc.2 j).1 (dt.loc.2 j).2.1 _
          (funext (dt.loc.2 j).2.2).symm (n0 _ p0 p1' j)).2
  refine ⟨v728589 ⟨_, _, _, _, a₀, ρ, w418446, w193074, _, ch.op.1, h₁, h₂⟩, ⟨fun j v => ch.pt (v.curry j),
    Pi.evalMonoidHom _, fun j v h => ⟨(ch.bij.1 _ (h j)).1, fun γ => (congrArg ch.pt
    ((w247546 γ h j).trans ((v783488.w300216 _ (h j)).trans (w583643.1 _ _).1))).trans (ch.bij.2 _ (w285406 _ (ch.bij.1 _ (h j)).1)).2.1⟩,
    fun j v h => ((ch.B.mulVecLin.toContinuousLinearMap.analyticAt _).comp (w385597 j v)).congr (((v783488.w207321.op _).eventually_mem
      h).mono fun w k => (congrArg _ (ch.bij.1 _ (k j)).2.symm).trans (ch.bij.2 _ (ch.bij.1 _ (k j)).1).2.2)⟩, J, 𝒮, Γ,
    ⟨⟨dt.mod.basis, a1⟩, ⟨w087246, size p1 (w100780 (w622047 _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self w838305).le) (w097175 (Nat.le_add_right _ _))), (p1 _ J _ _ w105579).1.trans
        (w097175 (by omega))⟩, ⟨w731638, w969539, fun w => (w120277 w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(w393090 p h).1.1.trans dt.loc.1, fun j => ?_⟩, (w393090 p h).1.2⟩, w330112⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self w838305).le).trans ((pow_add X m K).ge.trans (w097175 (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (w780697.le ((w393090 p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((w393090 p h).2 j).2.symm.trans (congrFun w991243 _)) (some c)⟩
end w581521.H.E
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224.R (w252309 w242273 w766869)
attribute [local irreducible] w399838.A
theorem w836893 {w608293 : ℕ} (p1 : w810138.w250134.w047994) (h3 : w810138.w250134.w478572) (f2 : w230523.w367924) {D : w063846} {C : D.v410370} {ζ : ℂ} (w684624 : w399838.H.w290879 w608293 C ζ) (m n : ℕ) (w747348 : m ≤ w608293) :
    ∃ c ≤ w399838.A 14 w608293, w488725 C ζ m n c := by
  have w774495 := w684624.w833574.w641148
  have w882505 := w684624.w882505
  obtain ⟨ce, w745872, w596958⟩ := w684624.w596958
  obtain ⟨c, qc, hC⟩ : ∃ c : ℝ, ⌈|c| * (C.r 3 + 1)⌉₊ ≤ w399838.A 2 w608293 ∧ w399838.H.w469619 C c := by
    obtain ⟨b, q, h⟩ := w684624.w222759
    have : C.r 3 ≤ w608293 := le_self_add.trans w684624.w684624.2.1
    refine ⟨b, (Nat.ceil_le.2 (show _ ≤ ((b * (C.r 3 + 1) : ℕ) : ℝ) by rw [Nat.abs_cast]; norm_cast)).trans ?_, h⟩
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  obtain ⟨e, qq, he⟩ := w810138.w527224.R.w540805 m ce (|c| * (C.r 3 + 1))
  refine ⟨e, by
    rw [qq]
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ w463224 hX hY w775528 W hW p hp ⟨q, a, q0, w087246, ha⟩ => ?_⟩
  clear qq qc w745872 w747348
  obtain ⟨⟨hz, hr⟩, φ, f1, w189500⟩ := w775528.w715738 p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, w892296]
  have w573381 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [w810138.w250134.v939105 φ (natCast_mem _ N) (w775528.bas.2 i), w810138.w250134.v009364, w189500]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, w560602⟩ := h3 _ L T w463224.basis _ (w463224.hs i).1
      have w531508 := w766869 φ (w463224.hs i).w564880 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, w573381] at w531508
      have := w810138.w994896.w680485 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (w560602 _ _ (one_le_pow₀ one_le_two) (w463224.hs i) k)).1) _ w531508
      exact ⟨this.1, this.2.trans (a2 ▸ w242273 w463224 i)⟩
  obtain ⟨k, w456038, w475049, w303567⟩ := w810138.w994896.w429451 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast w463224.pos.ne')
  have w824431 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (w303567 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have w660186 : C.w231743 k x := ⟨hτ, w456038, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ w824431 _) w882505.2, fun c c₁ => by
    have := div_mem (w824431 (I.u false c)) (w824431 (I.u false c₁))
    rwa [hr c, hr c₁, v343061, v343061, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.v489348 k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← v343061, ← hr c, mul_assoc]
    refine ⟨w303567 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have w743629 : ∀ x ∈ w377109 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [w810138.w250134.w273828 _ hx, w810138.w250134.w273828 _ hx]; rfl
    have w747348 := (w463224.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [w743629 _ (w810138.w250134.w113124 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [w743629 _ (w463224.hs _).w564880, w573381] at w747348
    have w583709 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (w747348.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, w570428⟩ := he X Y _ W hX hY hW (by simpa using w475049)
  refine ⟨(w596958 _ k _ w660186 ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨w512593, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (v381367 C).model.w344779 x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (w835386 t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (w570428.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) w512593 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((v381367 C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)
end w581521.H.E
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296 v145570 w377019)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
attribute [local irreducible] w399838.A
set_option maxHeartbeats 800000 in
theorem w616674 : w399838.H.w805224 := by
  intro w589918 ub c0 w032096 w712515 w887311 p1 h3 w541791 f2 re w228561 op w837161 w027384 w998696 w377134 w563344 w333691 w714186 w209681 w126156 w681299 w861064 D C ζ w608293 m n w684624 w747348 w583709
  classical
  have w774495 := w684624.w833574.w641148
  have w882505 := w684624.w882505
  have w596958 : w988602 C := w684624.w596958.imp fun _ h => h.2
  obtain ⟨c1, w087246, w596180⟩ := w277025 w589918 ub c0 w032096 w712515 p1 w541791 re w228561 op w684624 m n w747348 w583709
  obtain ⟨c2, w105579, w327405⟩ := w836893 p1 h3 f2 w684624 m n w747348
  obtain ⟨w915672, w358612, w861064⟩ := w399838.w693945.v687841 (i := 214) (w861064 D _ c2 (Fin n) (w684624.w833574.up (w399838.w693945.v381367 le_rfl)) w105579)
  obtain ⟨_, w837161⟩ := w837161 D C ζ w882505 m n w596958
  obtain ⟨_, w027384⟩ := w027384 D C ζ w882505 m n w596958
  obtain ⟨_, w998696⟩ := w998696 D C ζ w882505 m n w596958
  obtain ⟨_, w377134⟩ := w377134 D C ζ w882505 m n w596958
  obtain ⟨_, w563344⟩ := w563344 D C ζ w882505 m n w596958
  refine ⟨(c1 + 1) * w915672 + 1 + (c1 + 1) + w915672, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, ?_⟩
  clear w087246 w105579 w358612 w747348 w583709 w589918 ub c0 w032096 w712515 p1 h3 w541791 f2 re w228561 op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD w512847 w437290 w573381 hN
  have w468464 := hD.two
  have w857491 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, w275744, 𝒮, Γ, hC, s, hs, s1, rfl, w886459⟩ := w596180 L I T ξ x S X Z ev N hD ((w857491 (by omega)).trans w512847)
  replace hC := w050144 hC (w857491 (Nat.le_add_right c1 1))
  have w497214 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, w443008, M, hP, hG⟩ := w861064 g R (Fin m) (X ^ (c1 + 1) : ℕ) (v132272 w275744) 𝒮 Γ (by exact_mod_cast w468464.trans w497214)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) w275744, by simp [v132272]⟩ hC.w511153.1 hC.w511153.2.1 hC.w511153.2.2.2 hC.w511153.2.2.1
    (w327405 L I T ξ S X Z ev N _ w275744 g R 𝒮 Γ hD.mod w468464 w497214 hC)
  have hL := w377134 L I T ξ X _ w275744 g R 𝒮 Γ r y k β w443008 M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) → I.t → w226770 I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, w959722⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := w892296 (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, w810138.w250134.v939105 ev (w959722 _) (w810138.w250134.w713358 _ w959722 Q), hD.mod.w362701, e, zero_mul]
    exact (hC.w511153.1.mem s hs).1 (by simp [w965520, v132272, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.w362701, e, w810138.w250134.v767216])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) w497214)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ w437290 w573381 hN' with w387345 | ⟨w219439, w217272, w825977, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := w387345
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨w275744, w219439, hC.nd.1, hC.nd.2.2.trans (w857491 (by omega)), w217272, (w810138.w527224.w238551 w468464 w825977).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp w900349 w916073 => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) →
      w046834 K w915672 fun γ : Γ => lam R l (w293067 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp w900349 i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp w900349 i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.w362701, a, w810138.w250134.v701206 ev (w959722 _) (w959722 _), hD.mod.w362701, hD.mod.w362701, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (w810182 _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, w615437, w652802, hO, w230038⟩ := w209681 n r y hP.pos hP.ind
  have uH := w230038.1
  obtain ⟨q₀, hq₀⟩ := w887311 _ _ _ _ 𝒮 Γ hC.w511153.1 hC.w511153.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, w117176, hφ, hσ, w565575⟩ := w027384 L I T ξ _ w275744 g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ w615437
  obtain ⟨w521630, e1⟩ := hφ s hs
  have eT : (fun j => val w521630 (T j)) = fun j => val ev (T j) := funext fun j =>
    (w892296 (fun j => val w521630 (T j)) j).symm.trans (by rw [← e1.1, s1, w892296])
  haveI := (w837161 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod w468464 ok).2.1
  have w628036 : w810138.w250134.Over (w059768 T) (MvPolynomial.X 0) (w652802.comap G.j) := fun x => by
    have e : G.j (w059768 T x) = w059768 (fun i => w617739 r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (w059768 T) = w059768 fun i => w617739 r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun w117176.1 (finSuccEquiv n i)
        rw [w892296] at this
        simpa [w059768] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(w031609 (Λ := Λ) (m := m) G.j w652802).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (w617739 r y u₀, w468274 γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.w511153.1.w050415 _ γ.2 _ ((hP.w059037 i).2 u₀ uH)
  choose σ σa w357966 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), w468274 (x * a).1 (β i u₀) = w468274 x.1 (w468274 a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((v783488.w345179 g _).2 a.1 (w131378 hC ((hP.w059037 i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), v163401 (G.K T ξ) (σ i a) = v163401 (G.K T ξ) (σ i' b) →
      v163401 (G.K T ξ) (σ i (x * a)) = v163401 (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [w344230 G T ξ (w357966 _ _) (w357966 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (w951645 hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (w951645 hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have w969852 : ∀ i (a : Γ), ∀ h ∈ H, v163401 (G.K T ξ) (σ i (h * a)) = v163401 (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [w344230 G T ξ (w357966 _ _) (w357966 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (w951645 hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := v145570 fun ι : G.K T ξ →ₐ[v436134 T] L =>
    ∃ σ : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = v163401 _ σ
  have hI' : (⋃ i, Set.range fun γ => v163401 (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := w565575 s' h1
      obtain rfl : w617739 r y u₀ = w := w117176.1.trans (by simpa only [w810138.w250134.w521144] using up.1.symm)
      obtain ⟨β', w747348, rfl⟩ := hP.w668957 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' w747348
      exact ⟨i, ⟨γ, hγ⟩, (w344230 G T ξ (w357966 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨w459039, w367924⟩ := w333691 n L T hb (G.K T ξ) _ I₀ w628036 hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (w357966 i 1).2.1 I.z
    rw [this]; simpa using x0
  have w829096 : ∀ i, w652802.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s := fun i h => by
    have w465623 := (hL i).1
    obtain ⟨s, -, h2⟩ := w714186 _ r y _ w465623 ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (w230038.2.2 _ _ _ _ (w377019 r y).1 w465623 (w377019 r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have w473494 := fun i (γ : Γ) v' (h : w652802.valuation ((β i u₀).2 I.z) < 1) =>
    w563344 L I T ξ _ w275744 g R 𝒮 Γ r y (β i) (w443008 i) (M i) γ (κ i) u₀ w652802 m₀ l Y Λ (w293067 l v) v' hC (hP.w059037 i) w230038 lp
      (hP.w443008 i).2.2 (hP.w317477 i false) (hκ i (w829096 i h))
  refine ⟨G, w521630, w652802.comap G.j, { hD with mod := { hD.mod with
      w362701 := fun i => by rw [← e1.2.1 i, w886459]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    w998696 L I T ξ _ S X Z ev N _ w275744 g R 𝒮 Γ m₀ l Y Λ G hD hC w916073 ok, w628036, fun w344057 s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := w459039 (v163401 _ s')
    have e : v921748 G T ξ (w652802.comap G.j) (v163401 _ s') = v921748 G T ξ (w652802.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := w253640 I G T ξ (w652802.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := w973235 G T ξ w652802 (w357966 i γ) 1 1
    rw [e] at a
    exact ((w473494 i γ 1 (b.1.1 (a.1.2 h))).1 w344057).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := v145570 fun ι : G.K T ξ →ₐ[v436134 T] L =>
      (v921748 G T ξ (w652802.comap G.j) ι).valuation (w507285 G T ξ I.z) < 1 ∧
        v747052 Λ (w293067 l v) v' (w507285 G T ξ) (v413562 G T ξ) (v921748 G T ξ (w652802.comap G.j) ι) I.t
    have sat : v795985 (w652802.comap G.j) B := fun ι h ι' h2 => by
      have e : v921748 G T ξ (w652802.comap G.j) ι = v921748 G T ξ (w652802.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := w681299 _ k K w915672 (fun i => Set.range fun γ => v163401 (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := w367924 B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : w915672 ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (v436134 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ w915672 * I₀.card * Module.finrank (v436134 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : w652802.valuation ((β i u₀).2 I.z) < 1
        · exact w126156 Γ _ (fun γ => v163401 (G.K T ξ) (σ i γ)) (fun γ => lam R l (w293067 l v) v' (κ i) (M i) γ I.t) B K w915672 H (eqv i i)
            (w969852 i) (fun a ha => (w473494 i a v' h).2
            ((w973235 G T ξ w652802 (w357966 i a) (w293067 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (w829096 i h))
        · have : ((B : Set _) ∩ Set.range fun γ => v163401 (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((w973235 G T ξ w652802 (w357966 i a) (w293067 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := w253640 I G T ξ (w652802.comap G.j) s' (w293067 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end w581521.H.E
