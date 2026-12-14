import P.M59572
import P.M14196

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
open Filter Topology
variable {S : w911996}
theorem w514573 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w485162 : F.w814132) (w382937 : w447129) (w408590 : v512523) (log : w938007) (w929797 : w813492) (w665164 : w413910) (w481204 : w775030) (w646542 : w463601)
    (w479862 : Ext S → w784099 S) (x : Ext S) (rk : w275183 S) {D U₀} (s : Top.w488272 D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (w641148 : ∀ y ∈ D.X, y ∈ w398963 U₀ → w306800.w943200 D r₀ y) {c c' ζ} (_ : c' ≤ w608293) (w265582 : w399838.w814828.w134802 S D r₀ c c' ζ) (w113447 : ∃ c ≤ w608293, w399838.w693945.w131672 S D c)
    (id : ∃ c ≤ w608293, w399838.w693945.w742290 D c) : ∃ c ≤ w399838.A 12 w608293, w399838.w693945.w288116 S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, w265582⟩ := w265582
  obtain ⟨c₁, _, w113447⟩ := w113447
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, w575353, r1, w113447⟩ := w113447 y k η hi hh
  have w838305 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i w583709 w810668 w462446 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (w407332 w838305 r1 ((Real.log_le_self (by positivity)).trans (w693794 w838305 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have w042049 := w090264 w w462446 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, w265582, -, ce, -⟩ := w265582 p w y γ w583709 (w641148 y hi.1 hy) ((w494461 (R := R) (by omega) mk).1 m) (by omega)
    (w810668 ▸ w183225.1 σ.2 _ hz) (w113447 p w (mt (·.mul_right _) w462446) (w810668 ▸ w183225.1 σ.2)) (w810668 ▸ mk)
  obtain ⟨θ, e1, e2, w694113, ⟨N, n1, j, w570428⟩, N', w074350, w809400, w888237⟩ := ce x.ar.1
  obtain ⟨w085608, -, d1, d2, ⟨_, -, d3⟩, -⟩ := w265582.frob
  have w001209 : w343542 δ *ᵥ z = z := w934931 (W := (w343542 δ).mulVecLin.eqLocus .id).2 (fun a h => (w506176 δ a).trans (congrArg w729349 (d2 a h))) w265582.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z w265582.tor.1.1 θ N N' (p ^ j) w694113.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (w437417 (Rat.castHom ℝ) e1) ((w883293 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) w001209)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((w929797 D).1 𝔱 δ (Submodule.ext fun b =>
      w860166.trans (w265582.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) w570428 w809400 w888237
  have t := w665164 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk w265582
  obtain ⟨W', -, w392929, w705478, w231367, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o w553964 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast w541109 (w407332 p2 (w407332 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast w074350))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, w247127, w187560, w850106, -⟩ := t l o
  have u := w247127.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {w871141 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, w112488, rfl⟩ := w353201 log w553964 (mul_pos c0 w085608)
    rw [← w600122, w758509]
    refine w449865 ?_ _ (w437417 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (w488808 R l _)).2 a w112488).1 q))
    rintro _ rfl
    refine ⟨w871141 δ ^ f, pow_mem (w437417 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← w154936 v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map w850106 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => w646542 D U y _ (w481204 D U y ex.1).1 (w426852.2 (Submodule.span_mono (Set.image_mono (w173502 w485162 ex.1 ex.2.1))
    (w426852.1 (w344644.2 (w684524 (v959090 (v104270 R mk) (x.w265582.2.2.2.2.1 D σ y γ _ mk (w958473 hi.1)) v.κ) (w600122 v.κ a ▸ w437417 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)).2 a w553964).1)))))) (w902460 (sep.map (f := Rat.castHom ℂ)) ((w149089 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (w147135 w382937 log w929797 v e (fun τ => w479862 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) w553964 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := w449865 (W := W.map v.κ) (𝒜 := v784864 D (w871141 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (w769678 v.κ w187560 ω h).symm⟩]) π m
    have := (w779333.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (w247127.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (w247127.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w247127.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (w957964 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 w085608) o
  rw [← pow_mul] at h
  rw [← w227850 i w408590 log (show σ ∈ K R (3 ^ 2) from top.1) e o', w851904 i w929797 w392929 w705478 w231367 e, ← w851904 v.κ w929797 w247127 w187560 w850106 e]
  obtain ⟨a', q, q0, w112488, e'⟩ := w353201 log w553964 o'
  refine w444657 D.mem (w600122 v.κ a ▸ w437417 v.κ (Algebra.adjoin_le ?_ (w289356 log h w112488))) (w883293 _ (w488808 R l _).1.2)
    ((w488808 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', w758509]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end w581521.w248003.B
namespace w581521.w248003.w529457
open Matrix NumberField Module L w608183.w123324 B Filter Topology
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w415104 w370804)
open w209888 hiding v921748 v893965 w565168
open w209888.R (w445133 w671160 w405602 w121806 w210872 w190160 w451526 w342161 w768982 w420481)
open w608183 (Val w779333 v921748 w972854)
open w581521.LT (w512442 w953561 w894268)
open w926680 (w871141)
open scoped IntermediateField
variable {S : w911996}
theorem w555910 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w174216 : w387882) (w510753 : w761101) (log : w938007) (w378702 : w621504) (w481204 : w775030) (w322294 : w608183.w210422) (ty : w101737) {D U₀}
    (gen : ∃ c ≤ w608293, w399838.w693945.w886181 D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ w608293) (r2 : 2 < r₀) (w641148 : ∀ y ∈ D.X, y ∈ w398963 U₀ → w306800.w943200 D r₀ y)
    {c c' mm} (_ : c' ≤ w608293) (w265582 : w399838.w814828.w185776 S D r₀ c c' mm) : ∃ c ≤ w399838.A 9 w608293, w399838.w693945.w001724 S D U₀ mm c r₀ := by
  obtain ⟨-, w265582⟩ := w265582
  obtain ⟨b, _, w902116⟩ := gen
  obtain ⟨w⟩ := (w322294 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.w336717.1).1
  obtain ⟨g1, ⟨N, n1, w570428⟩, -⟩ := w902116 y U t B g m
  have n0 := w570428.1
  obtain ⟨r, k₁, _, w575353, w797567, w331580, w614456, h⟩ := w265582 y k η _ t ((B + 1) * N) (w641148 y i.1 hy) i o g1 (w694301 (by positivity) (B + 1) (by simp) fun a =>
    (w570428.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [w684624], h⟩) fun j => (g.w524655.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have w512593 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have w838305 : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    w541109 (le_of_eq_of_le (by push_cast; ring) (w407332 (w838305 p q) (v527400 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (w380233 (w838305 p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (w541109 (v527400 (a := B + 2) (by simp only [X]; linarith)) b))
        (v527400 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := w838305 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, w070838 x0 w575353 (by omega) (w797567.trans h0) (w093156 x0 _), inferInstance,
    w331580.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (w378702 k₁).2 q O σ p fun e => n ((w614456 q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn w706241 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (w488808 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ w183225.1 σ.2 a (l j)) (e ▸ hγ)
    ((w494461 (by omega) hγ).1 cn) (w510753 D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (w942966 w.κ).1 (v675756 w174216 w481204 g m ((w706241.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.w336717.1)
        ((w942966 _).2 (w616516 hA p)) ((w942966 _).2 (w616516 hA q)) (w672745 w.κ (w684624 t) ▸ (w942966 _).2 p') (w672745 w.κ (w684624 t) ▸ (w942966 _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨w090264 v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (w838305 p p.cast_nonneg)) (by omega))⟩
end w581521.w248003.w529457
namespace w581521.w248003.w172155
open Matrix w581521.L w581521.E.w590302 Module Filter
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w312257 w550453)
theorem w118950 {D : w063846} {c : ℕ} (h : w399838.w693945.w561236 D c) : ∀ {C : D.v410370} {y V t p} {v : w793557 p} {E x w 𝔱 δ₀}, N.w346609 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ v657442 D V ⊔ D.w481399 V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ w255866 D 𝔱 N z f d := fun ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => w860166.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
end w581521.w248003.w172155
namespace w581521.w248003.w300739
open Matrix w581521.L w581521.E.w590302 Finset
open w692049 (w277309 w962158 v080436)
open E (v734540)
open w209888 (w732326 w490593 w827376 v657442)
open w608183 (w682678 w476069 w872068 w733344 w858857)
open w608183.Ab (w399875)
open A (w791763 w051035 w550453 w312257 v142819 w815327)
open w172155 (w488112 w726870 w596272 w615437)
theorem w581127 {G : Type} [Group G] (u x : G) (k : ℕ) : (u⁻¹ * x * u) ^ k = u⁻¹ * x ^ k * u := by
  simpa using conj_pow (a := u⁻¹) (b := x) (i := k)
theorem w557934 {n : ℕ} {A : w427199 n ℚ} {b : w295602 n ℚ} (h : A *ᵥ b = b) (k : ℕ) : A ^ k *ᵥ b = b := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ, ← mulVec_mulVec, h, i]
theorem w314444 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w557745 : w430145) (w265582 : w413910) (w902116 : w802107) (st : w775030) (S : w911996) (w537118 : w209888.w361079) (ty : w209888.w101737) (D : w063846) (hn : D.n ≤ w608293)
    (hk : (w825663 D.L ℤ).det.natAbs ≤ w608293) (ta : ∃ c ≤ w608293, w399838.w693945.w561236 D c) {mm : ℕ} (w150603 : ∃ c ≤ w608293, w399838.w693945.w700725 D mm c) : ∃ c ≤ w399838.A 12 w608293, w399838.w693945.w015689 S D mm c := by
  classical
  obtain ⟨c₁, _, ta⟩ := ta
  obtain ⟨c₂, _, w150603⟩ := w150603
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (w825663 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, by subst hc; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ w356495 h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := w172155.w118950 ta h.w570199
  have nm := (w172155.N.v574921 st G h.w570199).2 _ ((ta.ker _).1.2 (w567354 _))
  obtain ⟨w042049, r₀, γ, c, e', δ, mk, w426998, ⟨mp, w130284⟩, w592866⟩ := h
  rw [w356495] at mk
  obtain ⟨d₂, d2, d3, w150603⟩ := w150603 𝔱 x _ z f d₁ w426998.tor.1 ta mp
  obtain ⟨N₁, n1, w807418⟩ := G.w336717.2
  obtain ⟨tg, ce, -⟩ := st D U y G.w336717.1.1
  have w649723 : ∀ M, v080436 p M → w858857 (w M) ∈ w399875 D := fun M q => ((w229411 D 3).2 _ (((w229411 D 3).1 _).1 (w426998.w555095 M q).1).1).2.2
  have h1 : ∀ M, v080436 p M → ∀ a ∈ v657442 D U, w277309 (w M).1 *ᵥ a ∈ v657442 D U := fun M q => by
    rw [← ((w902116 D).choose_spec y U t B G (ty D U y G.w336717.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.w107538 _).comap (w277309 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (w592866.2.2.1 M q).2 a i, _, (w592866.2.2.1 M q).2 b j, w954675.w059037 (w649723 M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (w476069 D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ w399875 D ∧ g.1 *ᵥ w684624 t = w684624 t :=
    ⟨⟨⟨{g | g ∈ w399875 D ∧ g.1 *ᵥ w684624 t = w684624 t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set w682678, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, w119390 p w W ∧
    ¬ w287700 (2 * D.n) (w076561 l (v657442 D U)) ((w076561 l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have w641148 : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : w872068 D.n l, (w496364 u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * w733344 l α ∈ w216463 D.n l ∧
        ∀ l' : w682678, l' ≠ l → w733344 l' α ∈ w216463 D.n l' ∧ ‖(w733344 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ w399875 D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ w962158 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • w277309 A ∧
        s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 z)} ∧ ¬ ‖(u⁻¹ * w733344 l (s ^ mm) * u).1‖ ≤ 1) ∧ ∀ N, v080436 p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((w733344 l (w858857 (w N)))⁻¹.1 * v734540 (w277309 (γ N)) * (w733344 l (w858857 (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 w335936 => by
    obtain ⟨nd, W, w247127, w072722⟩ := (hB l).1 m
    obtain ⟨W', w570230, w187560, -, -, w850106⟩ := w265582 D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ w042049 mk w426998 l (w641148 l m).2
    obtain rfl := w204920 w247127 w570230 v.hp.1 w042049 (w641148 l m).2
    have w392929 := w172155.w344757 w247127 v.hp.1 w042049 (w641148 l m).2 _ fun M q => w172155.w111245 (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, w624511, w886459, w407511, sj, w215507⟩ := w150603 l M nd.1.1.1.2 M0 w335936
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 w886459.2.1.isUnit
    have w550863 := w219224.1 (show w733344 l (s ^ mm) ∈ w216463 D.n l by
      rw [map_pow]; exact pow_mem (w466916 w886459 (l.2.coprime_iff_not_dvd.1 (w624511.of_dvd_right (dvd_mul_right _ _)).symm)) mm)
    obtain ⟨π, pj⟩ := w172155.v424999 (l := l) tg.1.2.1 w807418 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, w617143, w020316, w209388⟩ := w557745 _ D.L l ⟨_, D.mem⟩ (by have := (w641148 l m).1; omega) (by
        rw [← w367697 (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (w733344 l (s ^ mm)).1 (w172155.w753228 ta nd.1.1.1.1) pj (w172155.w295108 nm) (w172155.w459576 (w172155.w459576 (w172155.w520097 w187560) r1) w187560)
      (w815327.2 ⟨w473014 (Rat.castHom ℚ_[l]) (show D.Hom D (s ^ mm).1 from (w399875 D).pow_mem (x := s) s1 mm).1, w550863.1, _, (w733344 l (s ^ mm)).mul_inv, w550863.2⟩)
      (w172155.w227655 (l := l) ta ▸ w172155.w942674 (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ w827376 b = w827376 b by rw [← mulVec_mulVec, ← mulVec_mulVec, w850106 b a, mulVec_mulVec, (w615437 w187560.1.1).2, one_mulVec],
          (w172155.w310217 _ b).trans (congrArg w827376 (w557934 (s2 b a) mm))⟩) (w172155.w227655 (l := l) ta ▸ w215507) fun a => w072722 fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict w392929) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 w187560.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, w747348, w583709⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨w392929 _ w747348.1, _, w172155.w227655 (l := l) ta ▸ w747348.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (w051035 (w596272 w187560).1 _).trans (w583709.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (w051035 (w596272 w187560).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (w615437 w187560.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := w020316.isUnit_exp
    simp only [← hu, ← coe_units_inv, w791763 zero_le_one, w791763 (pow_nonneg l.1.cast_nonneg D.n)] at w209388
    refine ⟨u, ⟨⟨w209388.1, w209388.2.1⟩, fun M M0 w335936 => ?_⟩, ⟨s, s1, q, A, s2, w624511, w886459, w407511, sj, w209388.2.2.2⟩, fun N lv w269440 => ?_⟩
    · have w702372 : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, w560602, -, w531508⟩ := w537118 D _ y l M Z tg M0 w335936 w617143 w020316 _ (inv_pos.2 w702372)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : w682678, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, w560602 _ (ce ▸ G.w524655.1.1)⟩, w305471 ?_, fun l' a => ⟨w466916 a2 (nd l' a j), w770535 (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le w209388.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ w702372).1 (by rw [mul_one]; exact (w015743 (inv_pos.2 w702372)).2 w531508))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = w733344 l (w858857 (w N)) := ⟨_, rfl⟩
      have w802905 : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨w488112 _, w488112 _, (w791763 (norm_nonneg _)).1 (w247127 N lv)⟩
      rw [← o, show ω⁻¹.1 * v734540 (w277309 (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - v734540 (w277309 (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (w615437 w187560.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact w550453 w209388.2.2.1 (w985953 ⟨w209388.1, w209388.2.1⟩ (((w110838 w802905.2.1 _).trans (w312257 ((w962180 (w596272 w187560).1 _).trans ((w962180 (w596272 r1).1 _).trans
        ((w962180 (w596272 w187560).2 _).trans w802905.2.2))) (w550453 ((w110838 (w596272 r1).1 _).trans w802905.2.2) ((w962180 w802905.1 _).trans
          ((w791763 (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((w726870 w269440).trans_eq (mul_one _).symm)))
  have w361913 : ∀ T : Finset w682678, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 w780697 w991243 using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (w641148 l (hT m)).1; omega)).mul_left (w073250 (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : v080436 p N := hN ▸ w172155.w043570 v.hp.1 w042049 (v.hp.1.coprime_iff_not_dvd.1 (w073250 (l := ⟨p, v.hp.1⟩) (fun a => (w641148 _ (hT a)).2 rfl) _).symm)
    have w256362 : v080436 p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have w225860 : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : w682678 => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := v569708 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (w476069 D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ w399875 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ w962158 d s.1 :=
      ⟨⟨⟨{s | s ∈ w399875 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ w962158 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', w478365 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [w277309], by simp [w277309]⟩, fun _ => Iff.rfl⟩
    obtain ⟨𝒯, hT'⟩ : ∃ 𝒯 : Submonoid (w476069 D.n), ∀ r, r ∈ 𝒯 ↔ ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 z)} ∧ s ^ mm = r :=
      ⟨⟨⟨{r | ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 z)} ∧ s ^ mm = r}, by
        rintro _ _ ⟨a, a1, a2, rfl⟩ ⟨b, w747348, w583709, rfl⟩
        exact ⟨a * b, mul_mem a1 w747348, mul_mem a2 w583709, Commute.mul_pow (Units.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute w583709
          (Algebra.commute_of_mem_adjoin_self a2).symm)) mm⟩⟩, 1, one_mem _, one_mem _, one_pow _⟩, fun _ => Iff.rfl⟩
    have w544947 := v896483 𝒯 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, w624511, w886459, w407511, sj, w215507⟩ := w780697 l m
      have w269440 : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : w682678 => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have w729349 : ∀ a ∈ T, q.Coprime a := fun a b => w624511.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (w269440 a b c)).mul_left _)
      exact ⟨s ^ mm, (hT' _).2 ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (w624511.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (w729349 a b).pow_right _), w886459⟩, sj, rfl⟩, w215507, fun a b c => by
          rw [map_pow, ← w581127]; exact pow_mem (w391923 (u1 a b).1 (w269440 a b c) (w770535 w407511 (a.2.coprime_iff_not_dvd.1 (w729349 a b).symm))) mm⟩
    clear w780697 hB w265582 w150603 ta w902116 st w557745
    obtain ⟨ω, o⟩ : ∃ ω, ω = w858857 (w (N ^ 2)) := ⟨_, rfl⟩
    have w802905 : ∀ l : w682678, w733344 l ω ∈ w216463 D.n l := fun l => o ▸ w219224.2 ⟨w488112 _, w488112 _⟩
    have w731638 := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨w649723 _ w256362, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg w684624 (w592866.2.2.1 _ w256362).1)⟩)) g1)
    have w969539 : ∀ l : w682678, ‖(N : ℚ_[l])‖ * ‖(w733344 l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(w733344 l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (w726870 (w225860 l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (v324100 (inv_mem (w802905 l)) (w193343 (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (w193343 (w802905 l) (v324100 ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (w219224.1 (mul_mem (w802905 l) ((g2 l).2 m))).imp (mul_le_one₀ (w608183.w123324.w539718 N) (norm_nonneg _)) (mul_le_one₀ (w608183.w123324.w539718 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := w379001 fun l => (w449934 N (ω * g).1).trans_le (w969539 l).1
    obtain ⟨A₂, e2⟩ := w379001 fun l => (w449934 N (ω * g)⁻¹.1).trans_le (w969539 l).2
    obtain ⟨A₃, w694113⟩ := w379001 (X := (ω * g)⁻¹.1 * w277309 (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [w401602, map_mul]
      by_cases m : l ∈ T
      · have := (w962180 (w219224.1 ((g2 l).1 m)).1 _).trans ((w110838 (w219224.1 ((g2 l).1 m)).2 _).trans (w991243 l m _ w256362 (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (w225860 l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := w219224.1 (mul_mem (w802905 l) ((g2 l).2 m))
        exact (w962180 this.1 _).trans ((w110838 this.2 _).trans (w488112 _))
    have := w130284 N _ lv w731638.1 w731638.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [w694113, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (w427199 D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * v734540 B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := w544947 J (mem_powerset.1 m)
    obtain ⟨s₀, s1, -, w410163⟩ := (hT' s).1 s1
    obtain ⟨w624511, w886459, d, w407511, w215507⟩ := (hS s₀).1 s1
    have w033666 : s₀.1 ^ mm * w277309 (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s₀ ^ mm * (w858857 (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [w410163, ← o, mul_assoc, inv_mul_cancel_left])
    have w574061 : ∀ l, (u l)⁻¹.1 * v734540 (s * g).1 = ((u l)⁻¹ * w733344 l s * u l * ((u l)⁻¹ * w733344 l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * w733344 l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s₀.1, d, w624511, w886459, w407511, w215507, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (w193343 ((g2 l).1 (mem_powerset.1 m a)) (w574061 l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [w033666]; simp [w277309]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (w968726 zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (w962180 (w488112 A) _).trans (w219224.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← w574061, mul_assoc, show v734540 _ * v734540 _ = _ from (map_mul (v083616 ℚ_[l]) _ _).symm, ← w033666, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, w172155.w873529 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (w225860 l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (w361913 T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have w223984 : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.w566004.1 d2) w807418.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => w084195 (R := ℚ) D.mem ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (w361913 _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.w566004.2.1.trans w223984) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end w581521.w248003.w300739
namespace w581521.w248003.w172155
open Matrix w581521.L w581521.E.w590302 Module Filter NumberField
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w458773 w312257 w550453)
open B (w183225 w086941)
theorem w353982 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (ch : ∃ c ≤ w608293, w399838.w693945.w024799 c) (w378702 : w621504) (w953442 : w978735) (w408590 : v512523) (w083718 : w970650) (w265582 : w413910) (w902116 : w802107) (st : w775030) (w695023 : w705103)
    (sl : w792789) (w176001 : w334611) (S : w911996) (ty : w101737) {f₀ : ℕ} (_ : f₀ ≤ w608293) (D : w063846) (hn : D.n ≤ w608293) {mm : ℕ} (w059429 : ∃ c ≤ w608293, w399838.w693945.w015689 S D mm c)
    (tr : ∃ c ≤ w608293, w399838.w693945.w561236 D c) : ∃ c ≤ w399838.A 20 w608293, w399838.w693945.w000926 S D mm f₀ c := by
  obtain ⟨c₁, _, ch⟩ := ch
  obtain ⟨c₂, _, w059429⟩ := w059429
  obtain ⟨c₃, _, tr⟩ := tr
  obtain ⟨c₄, h₄, wf⟩ := w122095 D.n
  obtain ⟨w319233, h₅, w398810⟩ := w608183.w119390.w890531 ((D.n + 1) ^ (D.n + 1))
  replace h₄ : c₄ ≤ w399838.A 1 w608293 := h₄.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  replace h₅ : w319233 ≤ w399838.A 6 w608293 := h₅.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * w319233 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, by subst e₆; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h w338389 => ?_⟩
  have w093127 := (ty D U y G.w336717.1).1
  obtain ⟨s1, -, w624511⟩ := st D U y G.w336717.1.1
  obtain ⟨w942729, -, cm, -⟩ := w624511 e F
  obtain ⟨le, B', z, f, d, b', T⟩ := w118950 tr h.w570199
  obtain ⟨-, w032096, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.w336717.1.1 F T le
  obtain ⟨fd, fr, w022064, st'⟩ := w397363 T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := w086941 F₁
  have w506766 := w398810 F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.w455305.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.w455305.2.2.2.2 _ (w022064 σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, w271599, w246440, w059429⟩ := w059429 k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  replace h := h.w570199
  obtain ⟨w036891, nb, w807418⟩ := G.w336717.2
  obtain ⟨⟨Ω, w138154, w802905, w511153⟩, -⟩ := wf D.L e _ (w084195 D.mem) w942729 w032096
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * w036891 := ⟨_, rfl⟩
  have w042049 := h.1
  have w575353 : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.w566004.1; have := w807418.1; rw [hr]; positivity
  have w450000 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => w338389 _ (w802905 ω.2)
  choose l u _ l1 w079641 w166225 w285968 using fun ω : Ω => ch (w239167 F₁ ⊓ w239167 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (w248003.B.w455086 le_sup_left) (w248003.B.w455086 le_sup_right)⟩ (fun ρ m => ⟨w183225.2 fun a i => (congrArg (τ ω)
      (w183225.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (w239167 K).mul_mem ((w239167 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(w378702 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (w378702 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have w269440 : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' w123008 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := w118950 tr h'
    obtain ⟨-, ca', -, w221971, -⟩ := sl D U y e w123008 _ z' f' d' G.w336717.1.1 F T' le'
    have lv := w043570 v.hp.1 w042049 fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have w517423 := w043570 v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin w083718 (a := w871141 (w277309 (w (3 * N)).1)) (a' := (w871141 (w277309 (w' (3 * N)).1))⁻¹) w942729 w032096 w511153 fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := w086941 (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', w685942, w412269⟩, -⟩ := w953442 _ (u ω) (F₁ ⊔ K)
    have w721150 : ∀ {A : w870640}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ w239167 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (w412269 a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (w183225.1 j a m))
    exact w172155.N.v791119 w408590 w265582 w902116 st w695023 w176001 R G w093127 F s s' h h' T T' w032096 ca' w221971 w807418 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (w269440 ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (w269440 ω) cn
      (fun W => w059429 _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (w079641 ω)) lv w517423 w685942
      (w183225.2 fun a m => (w721150 le_sup_right (w166225 ω).2 a m).trans (w183225.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => w721150 le_sup_left (w166225 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have w702372 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have w850354 := Real.log_nonneg q0
    have w277002 : (0 : ℝ) ≤ B := B.cast_nonneg
    have w223984 : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (w506766.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.w566004.2.1.trans ‹_›)) (w271599.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have w501625 := Real.log_le_log (Nat.cast_pos.2 w575353) (Nat.cast_le.2 y2)
    have w822701 := Real.log_le_log (by positivity) (Nat.cast_le.2 (w246440.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at w501625 w822701
    have w372155 : ((w239167 F₁ ⊓ w239167 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((w378702 F₁).1.trans_le fr) ((w378702 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at w285968
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have w838305 : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using w138154)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((w285968 ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (w248003.B.w693794 w838305 _) (by linarith))) _)) _
    push_cast at w822701 w501625 w223984 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]
end w581521.w248003.w172155
namespace w581521.w248003.w529457
open Matrix NumberField Module L w608183.w123324 B Filter Topology
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w415104 w370804)
open w209888 hiding v921748 v893965 w565168
open w209888.R (w445133 w671160 w405602 w121806 w210872 w190160 w451526 w342161 w768982 w420481)
open w608183 (Val w779333 v921748 w972854)
open w581521.LT (w512442 w953561 w894268)
open w926680 (w871141)
open scoped IntermediateField
open w608183 (w789840 v071449 w943200)
open w608183 (w789840 v071449 w943200)
open w608183.w760293 (inj w855738 w681340)
open w209888.R (w569572 w392876)
theorem w867120 {S : w911996} (lv : F.w249175) (w485162 : F.w814132) (w305675 : w829697) (val : w026662) (w665164 : w413910) (log : w938007) (wf : v855993) (ta : w878625) (w883369 : w792789) (w481204 : w775030)
    (gen : w802107) (w322294 : w608183.w210422) (w374330 : w306800.w804866 S) (ty : w101737) (D' D : w063846) (mm : ℕ) : w399838.w693945.w645843 S D D' mm 1 := by
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex w731930 ev ⟨w042049, r₀, γ, c, f, δ₁, mk, w265582, -, -, w582664, w392221, -⟩ w338389 w706241 m0 H M w234606
  rw [ev] at mk
  rw [pow_one]
  have w410407 := gp.w336717.1.1
  obtain ⟨w942729, ae, ce, -, w802353, ge⟩ := (w481204 D U y w410407).2.2 e w731930.fac.1
  obtain ⟨_, w902116⟩ := gen D
  obtain ⟨g1, -, g2, w731638⟩ := w902116 y U t B gp (ty D U y gp.w336717.1).1
  have w130284 : D.w481399 𝔱 = 𝔱 := Submodule.ext fun b => w860166.trans (w265582.tor.2.1 b).symm
  obtain ⟨N, w652317, w807418⟩ := w265582.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N w265582.tor.1 w130284 w265582.reg.1 w807418 w265582.tor.2.2
  obtain ⟨⟨w816339⟩, w133764, -⟩ := w883369 D U y e 𝔱 _ _ _ _ w410407 w731930.fac.1 T (w582664.trans (sup_le_sup_left inf_le_left _))
  clear w902116 tt T
  have w603763 := w681340 w731930 w410407.1.2.1 (w569572 w485162 w410407) (w569572 w485162 ex.1)
  have hw : ∀ γ ∈ D.w499190 3, D.Hom D (w277309 γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have w364621 : ∀ M, v080436 p M → Commute (w871141 (w277309 (w M).1)) e := fun M u => ge _ (w265582.w555095 M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.w107538 _).comap (w277309 (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, w780697, rfl⟩
      exact Submodule.subset_span ⟨_, (w392221 M u).2 a u1, _, (w392221 M u).2 b w780697, w954675.w059037 (hw _ (w265582.w555095 M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : v921748 l), l ≠ p → ∃ W : w427199 D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, v080436 p M → w779333 u.toVal (u.ν M) (W - w871141 (w277309 (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {w871141 δ}, π * π = π →
        ∃ π' : w427199 D'.n ℂ, w779333 u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := w665164 D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ w042049 mk w265582 l lp
    have w553964 := log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := w444859 w553964.1 (log _ _ l _ ⟨_, D'.mem⟩ (w488808 R' l σ)).1 m0
    obtain ⟨id, w510753⟩ := w706241.2 l u A' lp a2
    replace w510753 := w510753 U' ex
    have cm := w258742 u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 w042049.ne).mul_left ((cp l lp).pow_left j)⟩) w364621
    have hm := w883293 u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, w831843 D.L (D.v804134 y) ≤ w831843 D.L V → u.κ ∘ A ∈ w831843 D.L (v015092 V) := fun h => w426852.2 (Submodule.span_mono (Set.image_mono h)
      (w426852.1 (w344644.2 (w600122 u.κ A ▸ w684524 (v959090 (v104270 R mk) (w374330 D _ y γ _ mk (w958473 w410407.1.1)) u.κ) (w437417 u.κ (w553964.2 A a1).1)))))
    have w747348 : ∀ a ∈ v015092 U, ad D'.L ℂ (u.κ ∘ A') *ᵥ w871141 β *ᵥ a = w871141 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (w121806 (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (w871141 β).mulVecLin).eqLocus ((w871141 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (w693447 β) (w827376 a) fun j => (congrArg (_ *ᵥ ·) (w608183.w123324.v337269 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [w608183.w123324.v337269, w600122, w672745, show (w693447 β).map u.κ = w871141 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have w583709 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := w802353.ge ⟨z, rfl⟩
      have w570428 := ce _ (n0 (w173502 w485162 w410407 gp.w336717.1.2.1))
      rw [← w855738 w731930.psi.1 q, w731930.psi.2 a h, mulVec_mulVec, ((w481204 D' U' y' ex.1).2.2 e' w731930.fac.2).2.2.1 _ w510753.1, ← mulVec_mulVec, w747348 a h,
        ← w731930.psi.2 _ (w344644.1 (n0 (w706476 w485162 w410407 gp.w336717.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact w855738 w731930.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← w570428, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (w305675 _ _ D.L D'.L _ w816339 e e' (ψ * W.map u.κ) (w871141 δ) _ (w084195 D.mem)
      ⟨w942729, w603763.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (w344644.2 (w190160 (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, w582664 u, b, le_sup_left (a := v657442 D U) v, rfl⟩)) s hs)), (w121806 (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (w342161 δ a).trans (congrArg _ ((w265582.tor.2.2 a).1 h))) hs, w510753.2.2 _ (w731930.fac.2.2.2.prop.2.1 (w603763.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (w883293 (Rat.castHom ℂ) w265582.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← w154936 u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, w731930.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), w603763.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, w603763.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine w583709 _ ((mulVec_mulVec _ _ _).trans (w210872 (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← w672745 u.κ, ← w608183.w123324.v337269]
    exact (w942966 _).2 (w616516 a1 (fx a h))
  obtain ⟨N₁, n1, w617143⟩ := v252668 w265582.sep.1
  obtain ⟨N₂, w570428, _, w020316⟩ := w392876 w485162 w410407 ex.1 w731930 1
  rw [one_pow, mul_one] at w020316
  obtain ⟨X, N₃, hX, w074350, w209388⟩ := w067874 (inj w603763) (fun i j => w986056 w570428 (w020316 i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, w717726⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have w335936 := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have w872806 : v080436 p (M * M₁) := ⟨mul_pos w234606.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), w234606.2.1.mul_right _, w234606.2.2.mul_left w335936⟩
  obtain ⟨hg, cg, st, w392221, lc⟩ := And.intro (w265582.w555095 _ w872806).1 (And.intro (w364621 _ w872806) (And.intro (w265582.step _ w872806) (And.intro (w392221 _ w872806).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ w872806))))))
  clear loc w364621
  generalize w (M * M₁) = g at *
  have e1 : w277309 g.1 * w277309 g⁻¹.1 = 1 := (w619373 g).1
  have mm : ∀ A B : w427199 D.n ℚ, w871141 (A * B) = w871141 A * w871141 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have w694113 : w871141 (w277309 g.1) * w871141 (w277309 g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have w924294 := IsUnit.of_mul_eq_one _ w694113
  obtain ⟨mp, t1, t2, w823203⟩ := w296908 (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨w265582.tor.1, w130284, w265582.tor.2.2⟩ w807418 rfl rfl
  have w743629 : 𝔱.map (w277309 g.1).mulVecLin ≤ v657442 D U ⊔ w525304 D U t := Submodule.map_le_iff_le_comap.2 fun a h => w392221 a (w582664 h)
  rw [← v286093.w555126] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨w110854 (w110854 (hw _ hg) w265582.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ w823203 ▸ w265582.sep⟩,
    w731638 _ ⟨t1.1.1, g1.1.2.1, w156905.2 w743629 t1.1.2.2⟩, w743629⟩, ⟨d, by omega, w706241.1, j, fun π hπ e2 a w276667 i => ?_⟩,
    w403806 wf w942729 w133764 w338389 (hw _ hg).1 w924294 cg, w405602 st.2 (by omega) (dvd_mul_right _ _), w405602 st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := w449865 (W := w871141 (w277309 g.1)) (𝒜 := Algebra.adjoin ℂ {w871141 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 w694113, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := w924294.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have w872534 := w889659 (w646014 g⁻¹.1) (w889659 (N := 1) w209388 (by rwa [Nat.cast_one, one_smul]))
  have w174531 := hn ▸ w889659 w020316 (w889659 (w646014 g.1) (w889659 (w617143 π₀ h0 e0) w872534)) i
  have w450000 : w871141 (w277309 g.1) *ᵥ w871141 (w277309 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, w694113, one_mulVec, mulVec_mulVec, hX]
  generalize w871141 (w277309 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, w871141 (w277309 g.1) = G at w872534 w174531 w450000 sc w924294 cg lc
  have w456038 : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (w322294 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u w042049.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, w731930.psi.1])
    have r : e * π * e = e * π := w924294.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact w855738 w731930.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, w450000, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', w481483⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (w986056 n0 w174531)) fun l _ u lp => by
    obtain ⟨W, -, -, w962180, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, w717726, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (w873529 u.toVal _) (u.ν.nonneg _)
    refine w596958 q ((one_le_inv₀ s0).2 (w873529 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => w170087 w322294 _ (w020316 i) ⟨_, hn⟩ n0)
      (fun i => w170087 w322294 _ (w617143 π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) w962180 a1 (w170087 w322294 _ w872534 ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (w322294 3).2.1 _ _ (by rw [w450000, mulVec_mulVec, w731930.psi.1]; exact w276667 i)) i
    field_simp
    exact s1
  rw [w456038]
  simp only [Pi.smul_apply, smul_eq_mul] at w174531 w481483 ⊢
  refine w255256 (w335936.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul w174531 using 1
    have := congrArg (Nat.cast : ℕ → ℂ) w717726
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul w481483 using 1
    push_cast
    ring
end w581521.w248003.w529457
