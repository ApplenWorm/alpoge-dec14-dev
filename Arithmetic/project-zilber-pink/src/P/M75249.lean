import P.M85756
import P.M93713
import P.M64508

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w105255
open w581521 Matrix Complex w581521.L w581521.w926680.A w581521.w569026.w544176 Function
open W (v699051 w748115 v426578 w039537)
open w926680 (w277309 w380327 w816164 w738794)
open w964983 (v930430 w731612)
open w964983.P (w350410 w893910)
open w693945 (v381367 w220534 w857491 v665522 w249014)
variable {F : ℕ → ℕ} {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {N : ℕ} {v : w427199 D.n ℤ}

theorem w314679 (p : φᵀ * w825663 D.L ℚ * (φ * ψ) = φᵀ * w825663 D.L ℚ) (w314287 : 0 < N) (e : v.map (Int.cast : ℤ → ℚ) = (N : ℚ) • (φ * ψ)) {η : w473129 D.n}
    (a : w323984 D.L D.y₀ η) : D.v547096 ((w459656 φ).map (w277309 η).mulVecLin) N (η.1 * v * η⁻¹.1) := ⟨w314287, fun x => by
  rw [show w684624 ((η.1 * v * η⁻¹.1) *ᵥ x) = (w277309 η * (N : ℚ) • (φ * ψ) * w277309 η⁻¹) *ᵥ w684624 x from funext fun i =>
    ((Int.castRingHom ℚ).map_mulVec _ _ i).trans (by rw [Matrix.map_mul, Matrix.map_mul, ← e]; rfl)]
  refine ⟨⟨_, ⟨(N : ℚ) • ψ *ᵥ w277309 η⁻¹ *ᵥ w684624 x, trivial, rfl⟩, ?_⟩, ?_⟩
  · simp only [mulVecLin_apply, ← mulVec_mulVec, smul_mulVec, mulVec_smul]
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact w775305 (w011396 η).1 (w924887 a) w804354 p _ _ w⟩

theorem w081949 (cn : w964983.w731612) (w595371 : w738794) (w857745 : w569026.w260610) (red : w581521.w883958) (w665339 : w581521.F.w194522) (w092225 : w964983.w388141) (bp : w964983.w412839) (sl : w964983.w067304) (w541791 : w964983.w383603)
    (fg : w569026.w541723) (w599009 : w581521.F.w997614) (g : w265480 F) (w293067 : w883958 F) : w424432 F := fun H D φ R w352859 w563522 s' s sq b em B t M lv => by
  obtain ⟨h, e0, -⟩ := w914547 s' s b
  obtain ⟨j, w271445, w630743, w367541, w030712⟩ := w963729 cn w595371 w857745 red w665339 w092225 bp sl w541791 fg w569026.w249253.w518440 D H φ R R s s' b
  have e1 := (Nat.div_le_self D.n H.n).trans w563522.2.1.1
  generalize D.n / H.n = e at h e0 w630743 w367541 w030712 e1
  have n0 : (w825663 H.L ℤ).det ≠ 0 := fun z => w084195 (R := ℚ) H.mem (((Int.castRingHom ℚ).map_det (w825663 H.L ℤ)).symm.trans (by rw [z, map_zero]))
  have hq := w011351 sq
  obtain ⟨ψ, i, p, hd⟩ := w638888 (κ := w825663 D.L ℤ) e0 n0 (Matrix.map_injective (Rat.cast_injective (α := ℝ)) (show w343542 _ = w343542 _ by
    have k : ∀ D : w063846, w343542 ((w825663 D.L ℤ).map (Int.cast : ℤ → ℚ)) = w825663 D.L ℝ := fun _ => Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [w932100, w932100, k]
    exact h.w825663.trans (by rw [← k]; ext; simp [w343542]))) hq
  have t1 := g.mono t
  have t2 := t1.trans (w963061 g _)
  have t0 := (w963061 g R).trans t2
  have w774495 : w524132 (F (F B)) := w352859.1.trans t0
  have w930011 := (toF g (w693945.w957665 w352859.1 ⟨w352859.2.1.1, fun i k m => Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le (w352859.2.1.2 i k m))⟩)).trans t2
  have w087246 : R.factorial ≤ F (F B) := (toF g (j := 1) (w249014 w352859.1 (j := 0) le_rfl)).trans t2
  have w966260 : e * (w825663 H.L ℤ).det.natAbs ^ 2 * R.factorial * R.factorial ≤ A 4 (F (F B)) :=
    v665522 w774495 (v665522 w774495 (v665522 w774495 (v381367 (e1.trans t0)) (w857491 w774495 (j := 0) w930011 (w220534 w774495 (by omega)))) (v381367 w087246)) (v381367 w087246)
  have w314287 := mul_pos (mul_pos (mul_pos e0 (pow_pos (Int.natAbs_pos.2 n0) 2)) R.factorial_pos) R.factorial_pos
  generalize e * (w825663 H.L ℤ).det.natAbs ^ 2 * R.factorial = d at hd w314287 w966260
  generalize R.factorial = q at hq w314287 w966260
  choose v w573381 using fun a c => Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hq a u) (hd u c))
  replace w573381 : (of v).map (Int.cast : ℤ → ℚ) = ((d * q : ℕ) : ℚ) • (φ * ψ) := Matrix.ext fun a c => (w573381 a c).trans (by
    simp only [Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨L, hL⟩ : ∃ L, 2 * (F (F R) * (d * q) ^ 2) + 1 = L := ⟨_, rfl⟩
  have L1 : L ≤ A 8 (F (F B)) := hL.ge.trans (w693945.ad w774495 (v665522 w774495 (w220534 w774495 (by omega))
    (v665522 w774495 (v381367 (g.mono t1)) (w857491 w774495 w966260 (w220534 w774495 (by omega))))) (w220534 w774495 (by omega)))
  have w064955 : M * L * (d * q) ≤ A 10 (F (F B)) := v665522 w774495 (v665522 w774495 (v381367 (lv.2.2.trans ((w963061 g _).trans (w963061 g _)))) L1) (w693945.up w966260)
  have M0 := mul_pos (mul_pos lv.1 (show 0 < L by omega)) w314287
  have w654583 := (lv.2.1.mul_right L).mul_right (d * q)
  have f2 : ∀ {a j}, a ≤ A j (F (F B)) → j ≤ 18 → a ≤ F (F (F (F B))) := fun u w => u.trans ((w599283 w _).trans (w014652 g 2 _))
  have w337210 : ∀ B, A 9 (F (F (F (F (F B))))) ≤ w733626 F B := fun B => (g.le _).trans (w429721 g (j := 6) (k := 99) (by omega) B)
  obtain ⟨w, r, z, E, V⟩ := em _ (f2 (j := 0) t0 (by omega)) _ ⟨M0, w654583, f2 w064955 (by omega)⟩
  obtain ⟨q', q0, w105579, w384715⟩ := w569026.w249253.w771456 D H φ _ s s' ⟨w569026.w708367.w278755 b.1 t0, b.2.1, b.2.2.1, b.2.2.2.1,
    b.2.2.2.2.1.trans (Nat.cast_le.2 t0), b.2.2.2.2.2⟩ ((Int.natCast_natAbs _).symm.trans_le (Nat.cast_le.2 w930011))
  replace w384715 := fun γ m => (w384715 _ γ m).imp fun _ u => And.intro (w912113 (dvd_mul_left (M * L * (d * q)) 3) u.1) u.2
  have l := w569026.w725121.w441847 (D := H) (mul_pos M0 q0) (w654583.mul_right q')
  have l' := Subgroup.relIndex_dvd_of_le_left (H.w499190 3) (show _ ≤ v024928 (w534253 φ) (H.w499190 M) (D.w499190 (M * L * (d * q))) from fun γ m =>
    w081282.2 ⟨w912113 (((dvd_mul_right M L).mul_right _).mul_right q') m, w384715 γ m⟩)
  have w623347 : w524132 (F (F (F (F (F B))))) := (f2 (j := 0) w774495 (by omega)).trans (w963061 g _)
  have hh : H.Hom D φ := ⟨b.2.2.1, b.2.2.2.1⟩
  have w358612 : q' ≤ A 2 (F (F B)) := w105579.trans (w857491 w774495 (w693945.ad w774495 (j := 0) le_rfl (w220534 w774495 (by omega))) (w220534 w774495 (by omega)))
  have v1 : (M * L * (d * q) * q') ^ H.n ^ 2 ≤ A 12 (F (F B)) :=
    w857491 w774495 (v665522 w774495 w064955 (w693945.up w358612)) (w857491 w774495 (j := 10) (v381367 (w352859.2.1.1.trans t0)) (w220534 w774495 (by omega)))
  have v2 : e * w + r ≤ A 9 (F (F (F (F (F B))))) := w693945.ad w623347 (v665522 w623347 (j := 7) (v381367 ((f2 (j := 0) (e1.trans t0) (by omega)).trans
    (w963061 g _))) (v381367 (le_of_add_le_left E.pos.2.2.2.2))) (v381367 (le_of_add_le_right E.pos.2.2.2.2))
  refine ⟨v024928 (w534253 φ) (H.w499190 M) (D.w499190 (M * L * (d * q))), fun _ m => (w081282.1 m).1, e * w, r, fun y => j y ^ w • z (w343542 φ *ᵥ y),
    ⟨⟨fun _ m => w912113 lv.2.1 (w081282.1 m).1, Nat.pos_of_dvd_of_pos l' l.2.1, ((Nat.le_of_dvd l.2.1 l').trans l.2.2).trans
      ((v381367 ((f2 v1 (by omega)).trans (w963061 g _))).trans (w337210 B))⟩, v2.trans (w337210 B), fun B' u y c => ?_⟩,
    ⟨fun i => w169351.2 (And.intro (w367541 _ _ w _ w654583 w384715 (E.w357546 i)).1 fun γ m y hy => (w081282.1 m).2.elim fun δ k =>
      w630743 _ w _ w654583 (E.w357546 i) δ k.1 _ γ (w081282.1 m).1 k.2 y hy), mul_pos e0 E.pos.2.2.2.1, fun k f c =>
        w091202 (w030712 _ w r z _ 3 k f E three_pos c)⟩, fun x hx x' hx' ⟨c, c0, k⟩ => ?_⟩
  · obtain ⟨n, a, a0, a1⟩ := V (F (F (F (F B')))) (w045524 g 4 u) _ ⟨w672386 hh c.1, w914524 (w062780 (w352859.1.trans (t.trans u)) (w352859.2.1.1.trans (t.trans u))
      (w412931 sq (t.trans u)) c.2) ((toF g (j := 2) le_rfl).trans (w429721 g (j := 1) (k := 4) (by omega) B'))⟩
    have := pow_ne_zero w (w271445 y c.1.1)
    exact ⟨smul_ne_zero this n, a / j y ^ w, div_ne_zero a0 this, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ this]; exact w203318 (a1 i) ((w214441 9 _).trans (w337210 B'))⟩
  obtain ⟨γ, m, k⟩ := E.sep _ (v080706 hh hx) _ (v080706 hh hx') ⟨(j x' ^ w)⁻¹ * (c * j x ^ w), mul_ne_zero (inv_ne_zero (pow_ne_zero w (w271445 _ hx')))
    (mul_ne_zero c0 (pow_ne_zero w (w271445 _ hx))), by
      rw [mul_smul, mul_smul]; exact (eq_inv_smul_iff₀ (pow_ne_zero w (w271445 _ hx'))).2 k⟩
  obtain ⟨η, n, y⟩ := (w293067 D R w563522).1 _ (v080706 hh hx')
  have w236842 : ∀ η' ∈ D.w499190 3, ∀ x ∈ H.X, v089970 η (w343542 φ *ᵥ x') = v089970 η' (w343542 φ *ᵥ x) → ∀ a c,
      |(η'.1 * of v * η'⁻¹.1) a c| ≤ (F (F R) * (d * q) ^ 2 : ℕ) := fun η' n x hx k a c =>
    ((w293067 D _ (w892406 w563522 (w963061 g R))).2.1 _ _ _ _ y (by
      rw [k, ← w569026.w725121.w590317]
      exact (w599009 D D _ _ _ (w569026.w725121.w174531 n) (w115923 ⟨v080706 hh hx, (w898133 s' s b).1.2.1, w211200 φ ▸ ⟨_, w889875, rfl⟩⟩)).1)
      (w314679 p w314287 w573381 (la n)) a c).trans_eq (by norm_cast)
  have cm := congrArg (Int.castRingHom ℚ).mapMatrix (w848327 (((w229411 D _).1 γ).1 (w912113 (hL.dvd.trans ((dvd_mul_left L M).mul_right _)) m)).2
    (w236842 η n x' hx' rfl) (w236842 _ (mul_mem n (w912113 w654583 m)) x hx (by rw [w964983.P.w963817, ← k])))
  rw [map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix (of v) = _ from w573381, mul_smul_comm, smul_mul_assoc] at cm
  obtain ⟨δ, u1, w780697, -⟩ := w659146 i hh.1 hd hq (fun g A a e _ x hx => h.v037707 (Nat.cast_pos.2 e0) (by
    rw [add_zero, ← w555077 (show w656176 ℝ g * w343542 φ = w343542 φ * w343542 A by rw [← w555943, ← w932100, ← w932100, e])]
    exact w893910 a (v080706 hh hx))) m (smul_right_injective _ (Nat.cast_ne_zero.2 w314287.ne') cm)
  exact ⟨δ, w081282.2 ⟨w912113 (dvd_mul_right M L) u1, γ, m, w780697⟩, h.inj (k.trans (w663712 w780697 x))⟩

end w399838.w561525.w105255
