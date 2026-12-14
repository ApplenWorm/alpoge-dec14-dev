import P.M54956
import P.M67762
import P.M96093

set_option autoImplicit false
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

theorem v072991 {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {ev : w377109 T →+* ℂ} (w541791 : w745613) (op : w810138.w527224.w971083) (h : v827334 S X Z T ξ ev N) {Q : w273579 (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : w377109 T →+* ℂ) k, w634623 (Q.P k) (w364621 fun i => val φ (T i)) (val φ (ξ k)) = 0) {i} {F : Set ℂ} (hF : F.Finite)
    (hi : ∀ φ : w377109 T →+* ℂ, val φ (ξ i) ∈ F) : w328365 Q ({x | x.2 i = S i} ∩ w703009 T ξ) := by
  classical
  have a1 := w018520 h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (w530787 w541791 h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [w364621])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds ((hF.diff (t := {S i})).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 h0))))]
      with w ⟨ψ, p1, p2, w042049⟩
    exact ⟨_, p2, by_contra fun h => w042049 ⟨hi ψ, h⟩, ψ, funext fun o => by simp [w364621, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (w995734 h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, w364621] using norm_le_pi_norm w (finSuccEquiv n l)

theorem w511153 (w589918 : v783488.w832119) (ub : v783488.w803620) (c0 : w810138.w468798.v458626) (w032096 : v783488.w950737) (c2 : v783488.w817818) (p1 : w810138.w250134.w047994) (w541791 : w745613) (eqn : w666396)
    (re : w810138.w527224.w243048) (w228561 : w810138.w527224.w588512) (op : w810138.w527224.w971083) : w696546 := fun D C ζ w882505 m n _ => by
  classical
  choose 𝓔 w926895 using eqn D C ζ w882505
  obtain ⟨P, w047994, w260135⟩ := w882505.1
  obtain ⟨w229224, R⟩ := re m
  obtain ⟨c, Eq⟩ := w228561 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((w953189 (P.aeval (.X (none : Option (Fin (C.r 3)))))).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => w953189 f))
  obtain ⟨ch, hc⟩ := w589918 D
  obtain ⟨a₀, ρ, w418446, w193074, w583643, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → w427199 D.n (ZMod 4))ˣ = K
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * w229224), fun L _ _ _ I T ξ x S X Z ev N dt w512847 => ?_⟩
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
      exact w047994.mem_rootSet.2 this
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
