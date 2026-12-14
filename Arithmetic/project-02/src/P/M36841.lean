import P.M87277
import P.M04669
import P.M40265

namespace w439130.w902588.Height

open v581810
open scoped Classical NNReal

theorem w334136.gen {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {t : Ω}
    {b : w267866 L t} {S : w753444 L} {M : w289150 Ω F S} {X : Frame Ω F} (cl : w325526) (w590779 : w738162) (co : w186646)
    (ht : v696127 L t) (hg : 2 ≤ w236986 Ω F) (hM : w887255 X b.1 M) (x : w877358 Ω F) {n : ℤ} (hn : 1 ≤ n) {q : F}
    (hq : q ∈ X.R n 0) (h1 : w460837 X n b.1 q ≤ 1) : q * M.gen X (M.sp x) ^ n ∈ M.v129527 (M.sp x) ∧
      M.red (M.sp x).1 (q * M.gen X (M.sp x) ^ n) = M.w785338 X n q _ * M.w785338 X (-1) (M.gen X (M.sp x)) _ ^ n ∧
      ∀ j, x.v494659 (j - n * X.K x) q → x.v494659 j (q * M.gen X (M.sp x) ^ n) ∧ x.v010477 x.v901826 j (q * M.gen X (M.sp x) ^ n) =
        v325187 X n x.v901826 x j q * x.val (M.gen X (M.sp x) * X.D x.v901826) ^ n := by
  obtain ⟨-, f2, w207706, -⟩ := w590779 L Ω F t ht hg X b S M hM
  obtain ⟨v1, v2, -⟩ := w207706 (M.sp x)
  replace f2 := f2 (M.sp x)
  generalize M.gen X (M.sp x) = g at *
  have w586492 : g ≠ 0 := fun h => by simp [h, w289150.w393737] at v1
  have e : ∀ z, z ≠ 0 → q * g ^ n = q / z ^ n * (g / z ^ (-1 : ℤ)) ^ n := fun z hz => by
    have := zpow_ne_zero n hz
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have w573381 := (w522136 hM w590779 ht hg hn hq 1).1 h1
  have z0 : ∀ i, M.w393737 X (-1) i g = 1 → X.D (M.z i) ≠ 0 := fun i h h' => by simp [h', w289150.w393737] at h
  have w340883 : ∀ i, M.w393737 X (-1) i g = 1 → M.v i (q * g ^ n) ≤ 1 := fun i h => by
    rw [e _ (z0 i h), map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one]
    exact w573381 i
  have w902116 : ∀ y, M.Over y (M.sp x) → y.v494659 (n * X.K y) (g ^ n) := fun y hy =>
    Or.inr (by rw [y.w674486 cl.w633397 w586492, f2 y hy])
  refine ⟨⟨fun y hy => by simpa using y.w058150 cl.w633397 ((w183966 cl).1 hq y) (w902116 y hy), w340883 _ v1, w340883 _ v2⟩, ?_,
    fun j hj => ⟨by simpa using x.w058150 cl.w633397 hj (w902116 x (M.w827493 x)), ?_⟩⟩
  · rw [e _ (z0 _ v1), hM.w574632 _ _ _ (w573381 _) (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]),
      hM.tow398337.w096968 v1]
    rfl
  · have w617143 := x.w768506 cl.w477299
    obtain ⟨d0, w635076⟩ := X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 x w617143
    obtain ⟨-, -, -, -, -, -, a7, w955566, w595379, -⟩ := co Ω F X x _ w617143
    have u0 := mul_ne_zero w586492 d0
    have ou : x.v121985 (g * X.D x.v901826) = 0 := by rw [cl.w633397 Ω F x _ _ w586492 d0, f2 x (M.w827493 x), w635076, neg_add_cancel]
    have w884060 : x.v494659 0 ((g * X.D x.v901826) ^ n) := Or.inr (by rw [x.w674486 cl.w633397 u0, ou, mul_zero])
    have := w955566 j 0 _ _ ((w595379 n j q).1 hj) w884060
    rwa [add_zero, ← a7 _ w884060, x.v722519 cl u0 ou, ← div_inv_eq_mul g, ← zpow_neg_one, ← e _ d0, zpow_neg_one,
      div_inv_eq_mul] at this

theorem w939343 : w663873 := by
  intro cl w222759 w590779 co la lo L Ω F _ _ _ _ _ _ t ht hg X b S M hM x n hn j
  have := ht.char
  obtain ⟨-, f2, w207706, w816711, -⟩ := w590779 L Ω F t ht hg X b S M hM
  have w617143 := x.w768506 cl.w477299
  have d0 := X.w489988 cl.w041664 cl.w348956 cl.w302471 x w617143
  obtain ⟨-, -, -, -, w531508, w142267, a7, w955566, -⟩ := co Ω F X x _ w617143
  have reg : ∀ y, M.Over y (M.sp x) → y.v494659 0 (M.gen X (M.sp x) * X.D y.v901826) := fun y hy =>
    (w337047 co (y.w768506 cl.w477299) 0 _).1 (Or.inr (by rw [f2 _ y hy, zero_add]))
  have le : ∀ i, M.w393737 X (-1) i (M.gen X (M.sp x)) = 1 → ∀ h, M.v i (M.gen X (M.sp x) * X.D h) ≤ M.v i h :=
    fun i h => hM.w107538 i (v048733 X _) (by simp) (by simpa [w289150.w393737] using h.le)
  have ind : ∀ j : ℕ, ∀ h ∈ M.v129527 (M.sp x), x.v494659 j h → b.1 (x.v010477 x.v901826 j h) * v851782 M X b.1 x ^ j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro h hh h0
      rw [pow_zero, mul_one, Nat.cast_zero, ← a7 h h0]
      exact w623087.le ((hM.value _ h hh).2 x (M.w827493 x))
    | succ j ih =>
      intro h hh h0
      have h1 : x.v494659 j (X.D h / X.D x.v901826) := (w531508 _ _).2 fun l hl => by
        rw [w142267, (w531508 _ _).1 h0 _ (by push_cast; omega), mul_zero]
      have e : M.gen X (M.sp x) * X.D h = X.D h / X.D x.v901826 * (M.gen X (M.sp x) * X.D x.v901826) := by field_simp
      have := ih (M.gen X (M.sp x) * X.D h) ⟨fun y hy => (((lo Ω F X 0 _ ((la Ω F X).2.1 _).1).2 y _
        (y.w768506 cl.w477299)).2.1 (reg y hy) h).1 (hh.1 y hy), (le _ (w207706 _).1 h).trans hh.2.1,
        (le _ (w207706 _).2.1 h).trans hh.2.2⟩ (by simpa [← e] using x.w058150 cl.w633397 h1 (reg x (M.w827493 x)))
      have e2 := w955566 _ _ _ _ h1 (reg x (M.w827493 x))
      rw [add_zero, ← e, w142267, ← a7 _ (reg x (M.w827493 x))] at e2
      rw [e2, map_mul, map_mul, (w793448 (b := b) _).v157865 (by norm_cast), one_mul, mul_assoc] at this
      rwa [pow_succ', Nat.cast_succ]
  have one : ∀ q ∈ X.R n 0, x.v494659 (j - n * X.K x) q → w460837 X n b.1 q ≤ 1 →
      b.1 (v325187 X n x.v901826 x j q) * v851782 M X b.1 x ^ (n + j) ≤ 1 := fun q hq h0 h1 => by
    obtain ⟨g1, -, g2⟩ := w334136.gen cl w590779 co ht hg hM x hn hq h1
    have := ind j _ g1 (g2 _ h0).1
    rw [(g2 _ h0).2, map_mul, map_zpow₀, mul_assoc] at this
    rwa [zpow_add' (Or.inr (Or.inl (by omega))), zpow_natCast]
  intro q hq h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.w393737 X n i q
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
  have e : w460837 X n b.1 q = b.1 c := by rw [w816711 n hn q hq, hi, ← hc]; rfl
  by_cases c0 : c = 0
  · obtain rfl : q = 0 := by
      simpa [c0, zpow_ne_zero n (w222759.vertex L Ω F t ht X b S M hM.pre i).2.2] using (map_eq_zero _).1 (hc.trans
        (by rw [c0, map_zero]))
    simp [← w399998 X co w617143]
  have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
  have := one _ (Submodule.smul_mem _ c⁻¹ hq) (w600473 cl _ h0)
    ((w522136 hM w590779 ht hg hn (Submodule.smul_mem _ _ hq) 1).2 fun i => by
      rw [w182671 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact (w522136 hM w590779 ht hg hn hq _).1 e.le i)
  rwa [← w399998 X co w617143, map_smul, smul_eq_mul, map_mul, map_inv₀, mul_assoc, inv_mul_le_iff₀ cp, mul_one,
    ← e] at this

end w439130.w902588.Height
