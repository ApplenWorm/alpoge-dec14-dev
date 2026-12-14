import P.M99015
import P.M86607
import P.M98796
import P.M31920
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w806956
open Matrix w581521.w380013 w581521.w380013.w990750 w581521.w380013.w559729 w581521.w380013.K Filter Topology
open w581521.w380013.A hiding w569586
open w933418 (w940399 v159054 v083616)
open MvPolynomial (eval aeval)
theorem w383373 (ty : w372996) (nat : w123242) (fb : w010274) (w109143 : w476069.w271660) (w644784 : w460388) (red : w380013.w450873) (w293067 : w883958) (fd : F.w298796) (w924829 : F.w311857)
    (rk : v568754.w946046) : w806429 := by
  intro grp rat w042884 w656176 w387437 w037607 _ w353206 pos line bal w474034 w041929 D C g s
  obtain ⟨c1, c0, h1⟩ := w138531 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c2, -, h2⟩ := grp D C g s
  obtain ⟨w915672, -, h3⟩ := rat D C g s
  obtain ⟨w905775, -, h4⟩ := w042884 D C g s
  obtain ⟨w383179, -, h5⟩ := pos D C g s
  obtain ⟨w550517, -, w911673⟩ := line D C g s
  obtain ⟨w548892, -, h7⟩ := bal D C g s
  refine ⟨c1 + c2 + w915672 + w905775 + w383179 + w550517 + w548892, by omega, fun p _ e q l U t Λ P b γ η j ge ad bs pp _ us => ?_⟩
  classical
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, -⟩ := h3 p e q (by omega) P b γ bs
  have w962180 := (h4 p e q (by omega)).1
  obtain ⟨-, w277985, w063885⟩ := h5 p e q (by omega)
  obtain ⟨w384715, w460362⟩ := w052674 E bs
  have w085608 := (w063885 P 1 w384715).1 _ _ _ _ w460362
  rw [inv_one, Matrix.one_mul] at w085608
  obtain ⟨fl, w293545, -⟩ := w037607 D e.tow681938 U t P.y Λ P.E ⟨ge, w085608, ad⟩
  obtain ⟨i, G, gi, w925231⟩ := h7 p e q (by omega) P 1 w384715
  obtain ⟨J, w585370, rfl⟩ := E.w942977.1 ((r1 η j pp.1).2 pp.2.1).1
  have w309507 : ∀ n, J ^ n * J⁻¹ ^ n = 1 ∧ w231902 e.H ⊤ (J ^ n) ∧ w231902 e.H ⊤ (J⁻¹ ^ n) := fun n =>
    have u := (E.v905798 (.id _) (pow_mem w585370 n)).1
    inv_pow' J n ▸ ⟨mul_nonsing_inv _ (w433939 u), u, w860305 u⟩
  have st : ∀ n, 0 < n → v568754 P (η ^ n) (w364621 e J ^ n) := fun n h => by
    induction n, h using Nat.le_induction with
    | base => simpa using pp.1
    | succ n _ ih => rw [pow_succ, pow_succ]; exact ((r1 _ _ ih).1 _ _ pp.1).1
  have : ∀ a b, (p : e.W) ∣ ((J - 1) ^ e.s.N) a b := fun a b => Ideal.mem_span_singleton.1 (E.w382937 ▸ fun u => by
    have := pp.2.2 a b
    rw [← map_one (w364621 e), ← map_sub, ← map_pow] at this
    exact this.not_ge ((map_one e.v.ν).ge.trans (v456779.1 ((u.map e.ι).dvd (a := 1)))))
  choose M₀ m0 using this
  choose M₁ m1 using w317477 (M := of M₀) (Matrix.ext m0)
  obtain ⟨ε, ε0, w873955, M, hM⟩ : ∃ ε : ℕ → ℕ, (∀ n, 0 < ε n) ∧ StrictMono ε ∧ ∃ M : ℕ → w427199 e.s.N e.w.V, ∀ n,
      1 + (p : e.w.V) ^ (n + 2) • M n = (J⁻¹ ^ ε n).map e.ι := ⟨fun n => p ^ (n + 1 + e.s.N * (n + 1 + 1)), fun _ => pow_pos v387606.pos _,
    fun a b h => Nat.pow_lt_pow_right v387606.one_lt (by nlinarith), fun n => (-(M₁ (n + 1) * J⁻¹ ^ p ^ (n + 1 + e.s.N * (n + 1 + 1)))).map e.ι,
    fun n => by
      have := (w309507 (p ^ (n + 1 + e.s.N * (n + 1 + 1)))).1
      rw [m1, add_mul, one_mul, smul_mul_assoc] at this
      conv_rhs => rw [eq_sub_of_add_eq this]
      exact Matrix.ext fun a b => by simp [one_apply, apply_ite e.ι, sub_eq_add_neg]⟩
  have w606182 := (E.K ⊤).w113447 _ _ E.v.2 (Ideal.mem_span_singleton_self _)
  have w831843 := L.w115923 ge.1
  obtain ⟨N, w807418⟩ := (w924829 D U P.y w831843).1
  obtain ⟨v, w165243⟩ := ((w924829 D U P.y w831843).2.1 N).1 w807418
  obtain ⟨c, PP, cp, w293067⟩ := w293067 D
  have fin := PP.finite_toSet.biUnion fun P' _ => fd D P' c N cp
  have lv : w692049.v080436 p 3 := ⟨three_pos, dvd_rfl, K.w915672 E.v371353⟩
  have lc : ∀ {Λ} {Z : w295602 e.s.N e.w.V}, w135607 e.H e.μ Λ Z → w135607 e.H e.μ Λ (e.w.V.subtype ∘ Z) := fun h i n => h i fun z =>
    n (congrArg Subtype.val z)
  have ln : ∀ {Λ} {Z : w295602 e.s.N e.w.V}, w135607 e.H e.μ Λ Z → w231902 e.H ⊤ (ex e.H Z) ∧ w231902 e.H ⊤ (ex e.H (-Z)) ∧ ex e.H Z * ex e.H (-Z) = 1 ∧
      w321856 e (ex e.H Z) = ex e.H (e.w.V.subtype ∘ Z) ∧ w321856 e (ex e.H (-Z)) = ex e.H (-(e.w.V.subtype ∘ Z)) := fun h =>
    ⟨w993321 (w606182.w107602 h), w993321 (w606182.w107602 fun i n => h i (neg_ne_zero.1 n)), mul_eq_one_comm.1 (w606182.w881410 h), w606182.w477719 _ _, w606182.w477719 _ _⟩
  obtain ⟨n, n', lt, Z₀, t₀, z0, t0, H⟩ := v224196 w474034 E.v w606182 Λ G gi M (fun n => (hM n).symm ▸ w179757 (w309507 _).2.2 _) fun I => by
    choose R w575353 r using rel (C := C) rk i I
    refine ⟨∏ V ∈ fin.toFinset, R V, Finset.prod_ne_zero_iff.2 fun V _ => w575353 V, fun n Z ev z d f => ?_⟩
    rw [hM] at f
    have s := st _ (ε0 n)
    have ga := w121368 s.1
    obtain ⟨d', β, cd, hk, k, w460362⟩ : ∃ d β, Nat.Coprime d p ∧ w940399 D D d β ∧ w342685 p β * η ^ ε n ∈ w784683 D p 3 ∧ ∃ P' ∈ PP, D.v035323 P' c (v159054 β P.y) := by
      obtain ⟨-, d, α, cd, u, k⟩ := (h2 p e q (by omega)).2.2.1 _ ga
      obtain ⟨γ', g, P', m, r⟩ := w293067 _ ((w991288 u).2.1.2 _ w085608.1)
      exact ⟨1 * d, _, (one_mul d).symm ▸ cd, w138600 (w316940 g) (w991288 u), by
        rw [w439922, mul_assoc, ← w803080 u]; exact w459576 (w558873 E.v371353 (w859955 g)) k, P', m, by rw [w354353, w149260]; exact r⟩
    obtain ⟨n1, w570428, w074350, -⟩ := L.w748808 D D β U P.y (Q.w285445 hk) w831843
    have am : D.w668408 (U.map β.mulVecLin) (v159054 β P.y) := ⟨n1.1, n1.2.1, w211200 β ge.1.2.2⟩
    have w952638 : w925012 (P.v475459 (η ^ ε n)) 1 := by
      obtain ⟨-, ⟨h, m, -, f, mk⟩, -⟩ := bs
      obtain ⟨c, G, x, w383109⟩ := E.w383109 mk
      obtain ⟨⟨c', x', h', a⟩, b⟩ := E.hk P c _ _ w383109.2.1 _ s.1
      obtain ⟨k, w456038, w475049, w303567⟩ := b _ _ _ a
      obtain ⟨w, j, G', rfl, w630743, w429097⟩ := E.w702260 w383109 s.1 a
      obtain rfl := (E.w400288 a w429097.2.1 w237649.v419109).2
      obtain ⟨h, m', rfl⟩ := E.w942977.1 m
      rw [← map_mul] at a w303567
      exact ⟨isUnit_one, c', _, (h * j).map e.ι, (w179757 (E.v905798 (.id _) (mul_mem m' w630743)).1 _).1, fun u v o => Subtype.ext (w304167 (k := w292559 e (w364621 e (h * j))) w475049
        (w433939 (E.v905798 (e.K.subtype.comp e.W.subtype) (w193338 w456038)).1).isRegular (by rw [← w303567]; exact w384863 f e.K.subtype) u v o), by rwa [one_mul]⟩
    have rp' : w765278 3 1 (P.v475459 (η ^ ε n)) (v159054 β P.y) (P.E * v083616 β⁻¹) := ⟨w932978, w342685 p β * (P.a * η ^ ε n), by rwa [bs.1, one_mul], by
      rw [mul_one]; exact w494901 _ cd hk⟩
    choose Y hY using d
    have y : w135607 e.H e.μ Λ ((p : e.w.V) • Y) := fun i n => z i (hY i ▸ mul_ne_zero (pow_ne_zero 2 v918797) (right_ne_zero_of_mul n))
    have w942729 : ∀ {Z : w295602 e.s.N e.w.V}, w135607 e.H e.μ Λ Z → (∀ i, (p : e.w.V) ∣ Z i) → w943200 e 1 (e.w.V.subtype ∘ Z) := fun h d =>
      ⟨(pow_three _).trans ((w606182.map e.w.V.subtype).w881442 (lc h) (lc h) (lc h)), fun i => (v456779.1 (d i)).trans_eq (v176317.trans (pow_one _).symm)⟩
    have w419095 := w942729 y fun i => dvd_mul_right _ _
    obtain ⟨T, w837989⟩ := ((w063885 _ 1 w952638).2 _ (w942729 z fun i => hY i ▸ (dvd_pow_self _ two_ne_zero).mul_right _)).1
    obtain ⟨y', F', w039537⟩ := (w277985 3 1 _ _ _ lv rp').2.1 T w837989.1.1 (let ⟨_, _, _, _, _, _, a, _⟩ := w153213 w837989.1; a.2.1)
    obtain ⟨w, lw⟩ := ((w387437 D _ _ _ ((w063885 _ 1 w952638).1 _ _ _ _ rp')).2.2.2.2 _ w419095.1).1
    obtain ⟨i₀, -, li⟩ := w911673 p e q (by omega) 3 1 _ 1 _ _ _ w lv w952638 rp' w419095 lw
    choose S s1 s2 using fun a => li 1 (C.θ 3 · a) ⟨(C.base 3 three_pos dvd_rfl).1.w499379 a, fun y _ => (Q.w255983 e.v y a).trans_eq (pow_one _).symm,
      fun _ _ _ _ s h => (congrFun h a).trans (by simp)⟩
    obtain ⟨w793167, v1⟩ := Q.w977724 w353206 e.toLoc 0
    replace s2 := fun a => s2 a w793167 T y' F' (by
      rwa [show (w793167 .X).1 • e.w.V.subtype ∘ ((p : e.w.V) • Y) = e.w.V.subtype ∘ Z from funext fun i =>
        show (w793167 .X).1 * ((p : e.w.V) * Y i).1 = (Z i).1 by rw [v1, hY, zero_add, pow_one, sq, mul_assoc]; rfl]) w039537
    have ws : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.v460018 (U.map β.mulVecLin) 0 := lw.2.mono fun a u => (w570428.trans (w729383 am)).subset
      ⟨v159054 β⁻¹ (w a), fl ⟨_, fun i n => lc y i (right_ne_zero_of_mul n), w106151.1 ((w387437 D _ _ _ (w106151.2 u)).2.2.2.1 _ _
        (ex e.H (-(a • e.w.V.subtype ∘ ((p : e.w.V) • Y))) * P.E) (w991288 hk) (by
        rw [inv_one, Matrix.one_mul]; exact Matrix.mul_assoc _ _ _))⟩, (w354353 _ _ _).symm.trans (by rw [w518282 hk, w221738])⟩
    have t0 := (s2 i₀).1.2.1
    have w271016 := w834083 (e := e.toLoc) (Λ := ⊤) (w := fun k => p * ev (.X k)) fun _ _ => trivial
    obtain ⟨t1, t2⟩ := w925231 ev (T.v099498 (w364621 e (J⁻¹ ^ ε n))) y' (w292559 e (w364621 e (J⁻¹ ^ ε n)) * F') ⟨by
      have := (w962180 _ _ s.2.2).2.2.2.1 (w364621 e (J⁻¹ ^ ε n))
      rw [w943848, ← map_pow, ← map_mul, mul_eq_one_comm.1 (w309507 _).1, map_one, w819142] at this
      exact E.trans (w962180 _ _ this).1 ((w962180 _ _ w837989.1).2.2.2.1 _), by
      have := w106151.1 ((w387437 D _ _ _ (w106151.2 w837989.2)).2.1 (w321856 e _) (w179757 (w939312 (w939312 (ln w271016).2.1 (w179757 (w309507 _).2.2 _)) (ln z).1) _).1 (w384863 f _))
      have id : w321856 e (ex e.H (-v602423 e.toLoc fun k => p * ev (.X k)) * (J⁻¹ ^ ε n).map e.ι * ex e.H Z) * ex e.H (-(e.w.V.subtype ∘ Z)) =
          ex e.H (-(e.w.V.subtype ∘ v602423 e.toLoc fun k => p * ev (.X k))) * w292559 e (w364621 e (J⁻¹ ^ ε n)) := by
        rw [← (ln z).2.2.2.2, ← map_mul, mul_assoc, (ln z).2.2.1, mul_one, map_mul, (ln w271016).2.2.2.2]
        rfl
      rw [inv_one, Matrix.one_mul] at this
      rw [inv_one, Matrix.one_mul, show (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1 : w295602 e.s.N ℂ) = _ from
        w352259 (e := e.toLoc) (lc w271016) fun k => congrArg Subtype.val (w157924 (w := fun k => p * ev (.X k)) k).symm]
      exact ⟨this.1, (congrArg (w933418.Frame e.s T.y) ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * T.E) id).trans
        (Matrix.mul_assoc _ _ _)))).mp this.2⟩⟩ ⟨w932978, w039537.2.imp fun a u => ⟨u.1, w911472 u.2 _⟩⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (fin.mem_toFinset.2 (w460362.elim fun P' u => Set.mem_biUnion u.1 ⟨den E.v371353 w165243 hk cd ga k fun a m => ?_, _, u.2, n1⟩))
      ((congrArg (eval · _) (funext fun j => (t2 _).symm)).trans (r _ _ am (w074350.trans (w293545.symm.trans (Nat.card_congr ?_))) _ t1 fun F m s s0 => ?_))
    · induction ε n with
      | zero => rw [pow_zero, one_mulVec]; exact Submodule.subset_span ⟨a, m, rfl⟩
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        exact Submodule.span_le (p := (Submodule.span (w119390 p) (w929975 p '' (U : Set (w295602 D.n ℚ)))).comap η.mulVecLin).2
          (Set.forall_mem_image.2 fun a m => us a m) ih
    · exact ((e.s.low.subtypeEquiv (q := fun a => e.H.wt a.1 ∈ Λ) fun _ => Iff.rfl).trans ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (e.H.wt · ∈ Λ)).trans (Equiv.subtypeEquivRight fun _ => and_congr_left' (w422725 (e := e.toLoc)).symm))).symm
    have := Q.rel w793167 s1 (.X i₀ * aeval (fun a => .C (s * C.θ 3 y' i₀) * .X a) F) (ws.mono fun a u => by
      rw [map_mul, MvPolynomial.eval_X, w473680]
      by_cases z : C.θ 3 (w a) i₀ = 0
      · simp [z]
      · exact mul_eq_zero_of_right _ (m _ ⟨_, div_ne_zero (mul_ne_zero s0 t0) z, w a, u, fun b => by simp; ring⟩))
    simp only [← fun a => (s2 a).2] at this
    rw [map_mul, MvPolynomial.eval_X, w473680, pow_one, div_self t0, one_mul] at this
    refine (congrArg (eval · F) (funext fun a => ?_)).trans this
    simp [mul_assoc, mul_div_cancel₀ _ t0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (w873955 lt)
  have w745872 : e.C (w364621 e J) ^ (m + 1) = w321856 e ((J ^ (m + 1)).map e.ι) := (map_pow ((w292559 e).comp (w364621 e)) J _).symm
  refine ⟨m + 1, m.succ_pos, w041929 e.tow681938 Λ _ _ (w745872 ▸ (w179757 (w179757 (w309507 _).2.1 _) _).1) (fun _ => id) fun P h => v279909 z0 t0 P fun Z z d => ?_⟩
  obtain ⟨Z', W, z', w, f, f'⟩ := H Z z d
  rw [hM] at f f'
  have u := w433939 (w939312 (w939312 (ln w).2.1 (w179757 (w309507 (ε n')).2.2 e.ι)) (ln z').1)
  refine h _ ⟨lc z, _, lc z', ?_⟩
  rw [w745872, ← (ln z).2.2.2.1, ← (ln z').2.2.2.2, ← map_mul, ← map_mul, ← nonsing_inv_mul_cancel_left _ (_ * _) u]
  refine w384863 (w318516 (v165967 f' u) ?_) _
  rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex _ Z'), (ln z').2.2.1, mul_one, mul_assoc (ex _ _), ← Matrix.map_mul, hm, add_assoc, pow_add,
    mul_assoc (J⁻¹ ^ _), mul_eq_one_comm.1 (w309507 _).1, mul_one]
end w581521.w438664.w806956
