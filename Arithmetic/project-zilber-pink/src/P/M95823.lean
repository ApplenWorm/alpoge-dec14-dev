import P.M59695

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w862732
open w581521 w581521.w063846 Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : w063846} {a b r q m M R R' : ℕ} {y : V a → w295602 D.n ℝ} {T : Fin a → w473129 D.n} {O : Set (w295602 D.n ℝ)} {ψ : w295602 D.n ℝ → V r}
  {G : w295602 D.n ℝ → w290106 D.n q} {G' : w295602 D.n ℝ → w290106 q D.n} {S₀ : w892880 q} {S₁ : w290106 q D.n} {φ : V a → V r} {f : V a → V m} {ι : Fin r → Fin m}

theorem w893797 (c : v783488.w122178 D) (p : w949109 M y T) {z : V a} (u : z ∈ w229600 1 a) {g : w295602 D.n ℝ → ℂ} (h : w240050.w608761 D g (y z)) :
    AnalyticAt ℂ (fun w => g (y w)) z := w899827 c ((w113056.eventually_mem u).mono fun _ v => p.2.1 v) (p.2.2.1 z u) h

theorem w464948 (c : v783488.w122178 D) (p : w949109 M y T) (e : ∀ z ∈ w229600 1 a, y z ∈ O) (fr : w196953 D M b O ψ G G' S₀ S₁)
    (hT : ∀ j, (w964983.v930430 D (T j) - 1) ^ 3 = 0 ∧ w421579 R (T j)) (d : a ≤ R ∧ D.n ≤ R ∧ q ≤ R)
    (w779923 : ∀ z ∈ w229600 (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → w857491 b (‖y z‖ + ‖ψ (y z)‖) ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))) :
    v974137 R (fun z => G (y z)) (fun z => G' (y z)) fun j => w964983.v930430 D (T j) where
  dim := d
  w464246 i k := ⟨fun z u => w893797 c p (v379739 u) (fr.w499379.2 _ (e z (v379739 u)) i k).1, fun z u => w893797 c p (v379739 u) (fr.w499379.2 _ (e z (v379739 u)) i k).2⟩
  w317477 j := ⟨(hT j).1, fun l => ((p.2.2.2 j).2.1 l).units_val.map (Int.castRingHom ℂ).mapMatrix, fun i k =>
    (Complex.norm_intCast ((T j).1 i k)).trans_le (by exact_mod_cast ((hT j).2 i k).1)⟩
  w443008 z u := ⟨(fr.fl _ (e z (v379739 u))).1, fun j => by
    simp only [(p.2.2.2 j).2.2 z (v379739 u)]
    exact fr.inv _ (p.2.2.2 j).1 (hT j).1 _ (e z (v379739 u))⟩
  w779923 z u v i k := (fr.w779923 _ (e z (v379739 u)) i k).imp (·.trans (w779923 z u v)) (·.trans (w779923 z u v))

theorem w707052 (c : v783488.w122178 D) (p : w949109 M y T) (e : ∀ z ∈ w229600 1 a, y z ∈ O) (fr : w196953 D M b O ψ G G' S₀ S₁) (w408590 : w417231 R (w544874 1000 a) f)
    (hι : ∀ z ∈ w229600 (3 / 4) a, ∀ k, ψ (y z) k = f (w221971 z) (ι k)) (l : 1 + R + b ≤ R') :
    w911996 R' (fun z => Fin.append (f (w221971 z)) (w221971 z)) fun z => G (y z) := fun j => by
  obtain ⟨Ω, d, h⟩ := fr.w107538
  refine ⟨fun z => ∑ t, (2 * π * I * (w221971 z j * fderiv ℂ f (w221971 z) (Pi.single j 1) (ι t))) • (Ω t).map (eval (ψ (y z))),
    fun i k => ?_, fun z u i k => ?_⟩
  · refine (v921748.v078602 (u := fun t z => 2 * π * I * (w221971 z j * fderiv ℂ f (w221971 z) (Pi.single j 1) (ι t)) * eval (ψ (y z)) (Ω t i k))
      Finset.univ fun t _ => ?_).congr fun z _ => Matrix.sum_apply ..
    exact ((((v921748.v850030 (g := (w221971 · j)) ⟨Fin.natAdd m j, fun z _ => (Fin.append_right (f (w221971 z)) (w221971 z) j).symm⟩).mul
      (((w408590.2 (ι t) j).pull w032966).ext fun i => ⟨Fin.castAdd a i, fun z _ => (Fin.append_left (f (w221971 z)) (w221971 z) i).symm⟩)).w040872 _).mul
      (v921748.w130823 (u := fun z => ψ (y z)) (d t i k) fun s => v921748.v850030 ⟨Fin.castAdd a (ι s), fun z u =>
        (hι z u s).trans (Fin.append_left (f (w221971 z)) (w221971 z) _).symm⟩)).mono (by omega)
  · have n : AnalyticAt ℂ (fun w : ℂ => z + w • (Pi.single j 1 : V a)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have z0 : z + (0 : ℂ) • (Pi.single j 1 : V a) = z := by simp
    have ev : ∀ᶠ w : ℂ in 𝓝 0, z + w • (Pi.single j 1 : V a) ∈ w229600 (3 / 4) a :=
      n.continuousAt.eventually (w113056.eventually_mem (Set.mem_of_eq_of_mem z0 u))
    have w456038 := h (fun w => y (z + w • Pi.single j 1)) (ev.mono fun w v => e _ (v379739 v)) ((p.2.2.1 z (v379739 u)).comp_of_eq n z0) i k
    have dl : ∀ t, deriv (fun w : ℂ => ψ (y (z + w • Pi.single j 1)) t) 0 =
        2 * π * I * (w221971 z j * fderiv ℂ f (w221971 z) (Pi.single j 1) (ι t)) := fun t => by
      have H : HasDerivAt (fun w : ℂ => f (w221971 (z + w • Pi.single j 1))) (fderiv ℂ f (w221971 z) (v426578 z (Pi.single j 1))) 0 :=
        ((w408590.1 _ (w032966 u)).differentiableAt.hasFDerivAt.comp z (w285810 z)).hasLineDerivAt _
      refine (EventuallyEq.deriv_eq (ev.mono fun w v => hι _ v t)).trans ((hasDerivAt_pi.1 H (ι t)).deriv.trans ?_)
      rw [w433925, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [dl, z0] at w456038
    exact (HasDerivAt.deriv ((w893797 c p (v379739 u) (fr.w499379.2 _ (e z (v379739 u)) i k).1).differentiableAt.hasFDerivAt.hasLineDerivAt _)).symm.trans w456038

section
variable (w130284 : v783488.w832119) (w942977 : w153551) (w384715 : w976268) (un : w460411) (no : w759576) (w557745 : w943397) (w525304 : w024631) (cn : w171515)
  {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (w654583 : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : w580223 ζ F) (g : w207321 D b) (l : b ≤ R) (ac : w751243 D M θ ζ b O ψ) (fr : w196953 D M b O ψ G G' S₀ S₁)
include o in
theorem w844177 {j k : ℕ} (h : j ≤ k) (x : ℕ) : F^[j] x ≤ F^[k] x :=
  Function.monotone_iterate_of_id_le (fun x => (w693945.v381367 le_rfl).trans (o.w779923.le x)) h x
include w130284 w942977 w384715 un no w557745 w525304 cn M0 w654583 bs o g l ac fr

theorem v382616 (c : v476208 ζ R 1000 φ) (mp : Set.MapsTo φ (w544874 1000 a) (ψ '' O)) :
    ∃ 𝔉, w399838.F.w230701 D θ 𝔉 (fun δ e => w731930 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ w231743 a, ∃ w ∈ O, 𝔉 w ∧ w987681 (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := w130284 D
  have w464246 := c.1.w464246
  have w459012 : w524132 R := le_trans g.w942729.1 l
  have gp : ∀ k, ∀ x ∈ w544874 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    w942977 s ζ F R o w459012 a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (w464246 x u) k) (c.1.w412269 k)
  have w106687 : R ≤ F^[2] R := w844177 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp w106687
  obtain ⟨⟨w604354, -, m, w566685, f, w408590, w412269, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : w524132 S := le_trans w459012 w106687
  have w826752 := l.trans w106687
  have w253057 := g.w942729.2.1.trans w826752
  have w802905 : (1 : V a) ∈ w231743 a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (w952040 (by norm_num) w802905)
  obtain ⟨γ, hγ, w430765⟩ := ac.w305471 y₀ u₀
  obtain ⟨y, T, p, w253539, e⟩ := w384715 D M κ θ 𝒯 M0 w654583 bs s ζ b r O ψ a φ ac w464246 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (w952040 (by norm_num) w802905)
    have := w631615 (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (w693945.w857491 B (w693945.v665522 B (w693945.v381367 w826752) (w693945.v665522 B (j := 0) (w693945.w220534 B (by decide)) le_rfl)) (w693945.v381367 w826752)) (w693945.v665522 B (w693945.v381367 w826752) (w693945.v381367 le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact w253539 ▸ w430765.trans this
  obtain ⟨N, w110838, hT, gy⟩ := un D M (A 3 S) a y T (w833493 g (w693945.v381367 w826752)) (w693945.v381367 (w604354.trans w106687)) p n0
  rw [w693945.w400815] at w110838 hT gy
  have hψ : ∀ z ∈ w229600 (3 / 4) a, ∀ k, ψ (y z) k = f (w221971 z) (ι k) := fun z u k => (congrFun (e z (v379739 u)).2 k).trans (hι k _ (w032966 u))
  have w457948 : v974137 (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => w964983.v930430 D (T j) :=
    w464948 K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ w100586 (w110838.2.2 j j j).2, w410405 (hT j).2 (w693945.w743159 (by decide))⟩)
      ⟨w693945.v381367 (w604354.trans w106687), w693945.v381367 w253057, w693945.v381367 (fr.w499379.1.trans w826752)⟩ fun z u v =>
      w631615 (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => w764676 u j) (w693945.w220534 B (by decide))
        ((gy z u).trans (w025051 u v (w693945.v665522 B (w693945.w743159 (by decide)) (w693945.w857491 B (w693945.w220534 B (by decide)) le_rfl)) (w693945.w743159 (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (v379739 u)).2 ▸
          w586834 u (gp k _ (w925788 u)) (w693945.v381367 le_rfl) (w693945.v665522 B (w693945.w220534 B (by decide)) (w693945.v381367 w106687)))
        (w693945.w857491 B (w693945.v665522 B (w693945.v381367 w826752) (w693945.v665522 B (w693945.w220534 B (by decide)) le_rfl)) (w693945.v381367 w826752)) (w693945.v665522 B (w693945.v381367 w826752) (w693945.w743159 (by decide)))
  have fl : ∀ z ∈ w229600 (3 / 4) a, w559729 D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (v379739 u)).1).2
  obtain ⟨w603763, ho⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (w833493 g (w693945.v381367 w826752)) p (n0.trans (Nat.cast_le.2 (w693945.w743159 (by decide)))) w110838
    (fun j => (hT j).1) w457948 fl
  obtain ⟨Γ, w614768, hΓ⟩ := fr.w656176
  have cl := w525304 s ζ (A 9 S) a D.n q m f _ _ _ (w825663 D.L ℂ) (w693945.w641148 B) (w693945.v381367 (w566685.trans w106687)) (w408590.mono (w693945.v381367 w106687) subset_rfl)
    (fun i => (w412269 i).mono (w693945.v381367 w106687) subset_rfl fun _ _ => rfl) w457948
    (w707052 K p (fun z u => (e z u).1) fr w408590 hψ (w693945.ad B (w693945.ad B (w693945.w220534 B (by decide)) (w693945.v381367 w106687)) (w693945.v381367 w826752))) (w581521.L.w084195 D.mem)
    fun i k => ((v921748.w130823 (u := fun z => ψ (y z)) (w614768 i k) fun t => v921748.v850030 ⟨ι t, fun z u => hψ z u t⟩).mono
      ((mul_one b).trans_le (w693945.v381367 w826752))).congr fun z u => congrFun₂ (hΓ _ (e z (v379739 u)).1) i k
  rw [w693945.w400815] at cl ho
  obtain ⟨ι₀, h₀⟩ := ac.w456816
  refine ⟨_, cn D κ θ M _ a m q y T (fun z => f (w221971 z)) (fun i => ι (ι₀ i)) _ S₀ S₁ (w693945.w641148 B) (w693945.v381367 w253057) p
    (fun z u => (w408590.1 _ (w032966 (w279451 u))).comp (w762045 z)) (fun i k => (w457948.w464246 i k).1.mono w279451) (fun z u => ⟨?_, fl z (w279451 u), ?_⟩) cl,
    fun x u => ?_⟩
  · exact (h₀ _ (e z (v379739 (w279451 u))).1).imp fun c w => ⟨w.1, fun i => (w.2 i).trans (congrArg (c * ·) (hψ z (w279451 u) _))⟩
  · refine ((w584159 (w464246 _ (w032966 (w279451 u))).differentiableAt (im _ (w032966 (w279451 u))) (φ (w221971 z))).and
      (nhdsWithin_le_nhds (w113056.mem_nhds (v379739 (w279451 u))))).mono fun w v h => v.1 ?_
    rw [← (e w v.2).2, h, (e z (v379739 (w279451 u))).2]
  · obtain ⟨z, hz, rfl⟩ := w360776 u
    have w965372 : z ∈ w720778 a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, w733626, tr⟩ := ho z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := w557745 D _ a N (w833493 g (w693945.v381367 w826752)) (w482854 w110838 (w693945.w743159 (by decide))) w603763 (fun j => (z j).im) (fun j => (hz j).2) x hx w733626 _ tr
    rw [w693945.w400815] at this
    exact ⟨y z, (e z (v379739 (w279451 w965372))).1, ⟨z, w965372, rfl⟩, this, (e z (v379739 (w279451 w965372))).2⟩

theorem w667821 (w321856 : w310941 ζ R (Set.univ : Set (V r)) (w388782 ζ b)) :
    ∃ 𝔉, w399838.F.w230701 D θ 𝔉 (fun δ e => R * w731930 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O, ∃ γ ∈ D.w499190 M, 𝔉 (v089970 γ x) ∧ w987681 (A 8 (F^[2] R)) (v089970 γ x) := by
  obtain ⟨N, hN, a, φ, c, w321856⟩ := w321856
  have : ∀ i, ∃ 𝔉, w399838.F.w230701 D θ 𝔉 (fun δ e => w731930 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ w231743 (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ w987681 (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ w231743 (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ w544874 1000 (a i) := w952040 (by norm_num) u
      exact (v382616 w130284 w942977 w384715 un no w557745 w525304 cn M0 w654583 bs o g l ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k => ⟨k.1, fun x u _ => k.2 x u⟩
    · exact ⟨_, w065062, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨_, w623017 h ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := w321856 (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.w456816
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', w090228, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero w090228 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem top (w130284 : v783488.w832119) (ce : w550986) (w942977 : w153551) (w384715 : w976268) (un : w460411) (no : w759576) (w557745 : w943397) (w525304 : w024631) (cn : w171515) (w293067 : w931662) : w424917 := by
  intro D M κ _ θ 𝒯 M0 w654583 bs s ζ F b o g ⟨𝒪, n, w321856, h⟩ P sp
  have B := g.w942729.1
  have l : b ≤ F^[115 * b] b := w844177 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ v023688 (w733626 F) b := by
    have w583709 : b + b ≤ w733626 F b := ((w693945.ad B (w693945.v381367 le_rfl) (w693945.v381367 le_rfl)).trans (o.w779923.le b)).trans (w844177 o (j := 1) (k := 99) (by decide) b)
    have w747348 : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (w693945.w743159 (k := 9 + 9) (by decide)).trans (w693945.w400815.ge.trans ((o.w779923.le _).trans (o.w779923.mono (o.w779923.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, v023688]
    generalize w733626 F b = t at w583709
    rw [w733626, ← Function.iterate_mul]
    exact w844177 o (by omega) b
  have cl : ∀ r ≤ b, w310941 ζ (F^[115 * b] b) (Set.univ : Set (V r)) (w388782 ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (w844177 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  have : ∀ O : 𝒪, ∃ 𝔉, w399838.F.w230701 D θ 𝔉 (fun δ e => R * w731930 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.w499190 M, 𝔉 (v089970 γ x) ∧ w987681 (A 8 (F^[2] R)) (v089970 γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    w667821 w130284 w942977 w384715 un no w557745 w525304 cn M0 w654583 bs o g l ac fr (cl r ac.op.1)
  choose 𝔉 k k' using this
  have w106687 : R ≤ F^[2] R := w844177 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k k' w106687
  have w826752 : b ≤ A 8 S := w693945.v381367 (l.trans w106687)
  refine w493012 (w293067 D M κ θ 𝒯 M0 w654583 bs (A 8 S) _ _ P (le_trans B w826752) (g.w942729.2.1.trans w826752) (w410405 sp w826752) (fun x u => ?_)
    (w623017 k ((Fintype.card_coe 𝒪).trans_le n))) (fun x u => w361972 u (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 w826752))) fun δ e => ?_
  · obtain ⟨O, v, w⟩ := w321856 x u
    obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
    exact ⟨γ, hγ, ⟨_, p⟩, p'⟩
  · have t : ∀ x j, x ≤ A 12 S → x ≤ w731930 j (δ + e + v023688 (w733626 F) b) := fun x j p =>
      ((p.trans L).trans le_add_self).trans (w670175 (j := 0) j.zero_le)
    exact (w227787 (t _ _ (w693945.w400815.le.trans (w693945.w743159 (by decide)))) (w227787 (t _ _ (w693945.v381367 (l.trans w106687))) (w227787 (t _ _ (w693945.v381367 w106687))
      (w604282 _ (Nat.add_le_add_left L _))))).trans (w670175 (by omega))

end w399838.v999912.w862732
