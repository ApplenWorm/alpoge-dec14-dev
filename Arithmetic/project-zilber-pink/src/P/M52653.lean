import P.M43356

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix hiding inv_zpow
open w581521.w380013 w581521.w380013.K Filter
open MvPolynomial hiding funext
open w692049 (w793557 Eqv w277309 w042895 v558972 v166931)
open w933418 (w940399 v159054 v083616)
open w964983.P (w902096)
variable {D : w063846} {C : D.v410370} {p d M k κ j : ℕ} {α β : w427199 D.n ℚ} {f : w295602 D.n ℝ → ℂ} {x : w295602 D.n ℝ}

theorem w432474 (cn : w964983.w731612) (sl : w234091.SL) (w419095 : w624951.w190434) (w959335 : w288750) : w195365 := by
  intro D C p v k M w m h3
  have b := (C.base M m h3).1
  obtain ⟨k', w450000, w'⟩ := b.full
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v.hp.1.ne_zero
  have sc : ∀ κ f, D.w387038 M (k * κ) f → ∀ᶠ j : ℕ in atTop, w042895 C v M κ ((p : ℂ) ^ j • f) := fun κ f a =>
    (v832321 v cn sl w419095 w m a).mono fun j h => (w294367 v (w162713 w) h3).2 ⟨⟨(w902096 D).smul_mem a.1 _, fun γ c y q => by
      simp only [Pi.smul_apply, a.2 γ c y q, smul_eq_mul]; ring⟩, fun y q => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, v.hp.2, inv_pow, inv_mul_le_iff₀
          (pow_pos (Nat.cast_pos.2 v.hp.1.pos) j)]
        exact h y q⟩
  refine ⟨fun κ f => ⟨fun a => ((w294367 v (w162713 w) h3).1 a).1, fun a => (sc κ f a).exists.elim fun j h =>
    ⟨_, pow_ne_zero j p0, h⟩⟩, fun y q => ?_, fun S c y q n => ?_, fun u κ f i hu a => ⟨fun y c => (hu _).2 ?_,
      fun y₀ q n => ?_⟩⟩
  · obtain ⟨i, e⟩ := Function.ne_iff.1 (b.model.ne y q)
    obtain ⟨j, h⟩ := (eventually_all.2 fun a => sc k' _ ((congrArg (D.w387038 M · _) (by
      rw [← Nat.mul_succ, Nat.succ_pred_eq_of_pos w.1, mul_comm])).mp
        (w186267 (w638585 (w162713 ⟨w450000, w'⟩ i) k.pred) (w162713 ⟨w450000, w'⟩ a)))).exists
    exact ⟨k', fun x => p ^ j * C.θ M x i ^ k.pred, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun a =>
      (congrArg _ (funext fun x => (mul_assoc _ _ _).symm)).mp (h a)⟩
  · obtain ⟨T, t, rfl⟩ := (w959335 D M _ _ _ m h3 b S).2 c
    obtain ⟨f, a, e⟩ : ∃ f ∈ T, f y ≠ 0 := by
      by_contra! z
      exact n ⟨q, z⟩
    obtain ⟨i, P, h, -, rfl⟩ := t a
    obtain ⟨j, h⟩ := (sc (k' * i) _ (mul_comm _ k ▸ w638585 ((w' i _).2 ⟨P, h, fun _ _ => rfl⟩) k)).exists
    exact ⟨_, _, h, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun x z =>
      mul_eq_zero_of_right _ ((congrArg (· ^ k) (z.2 _ a)).trans (zero_pow w.1.ne'))⟩
  · have z := v.ν.pos c.2.1
    obtain ⟨-, l, e⟩ := w285094 (C := C) v c.1
    rw [map_div₀, map_pow, div_le_one (pow_pos z κ)]
    exact (a.2.1 y c.1).trans (pow_le_pow_left₀ (w285094 v c.1).1.le (e.trans_le ((div_le_one z).1
      ((map_div₀ v.ν _ _).symm.trans_le ((hu _).1 (c.2.2.1 l))))) κ)
  have t := w414554 (w162713 w i) h3
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w450000.ne'
  obtain ⟨P, p1, p2⟩ := (w' (k * κ) _).1 ((congrArg (D.w387038 M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (w186267 ((w294367 v (w162713 w) h3).1 a).1 (w638585 t (κ * l))))
  obtain ⟨Q, w087246, w105579⟩ := (w' (k * κ) _).1 ((congrArg (D.w387038 M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (w638585 t (κ + κ * l)))
  exact ⟨_, P, Q, p1, w087246, (w105579 y₀ q).symm.trans_ne (pow_ne_zero _ n), fun y c z => by
    rw [← p2 y c, ← w105579 y c]
    simp only [pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ z)]⟩

theorem w055743 (cn : w964983.w731612) (sl : w234091.SL) : w979626 := fun w962180 cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := w940399 D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (v728589 k β (C.θ 3 · i) y) ≤ p ^ a * v558972 C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (w285445 b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((w962180 D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (v728589 k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact w414554 (s k _ (w162713 w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (w285094 v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (v558972 C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, w940399 D D (p ^ j) α → ∀ y ∈ D.X, v558972 C v (v159054 α y) ≤ p ^ a * v558972 C v y * v.ν (D.w825404 (v083616 α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : w940399 D D (p ^ j) β := by
      have := w138600 (w316940 (inv_mem g)) b
      rwa [e, ← mul_assoc, show w430843 γ⁻¹ * w430843 γ = 1 from (L.w619373 γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := w285094 (C := C) v (x := v159054 α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← w788502 cn (w162713 w i) g b' z, ← e, v728589, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (w337968 cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, w162713 w, fun α b y z y' z' => ?_⟩
  have w780697 := u _ (w991288 b) (v159054 α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((w337968 cn b z').2 α⁻¹)
  simp only [w840396 b, w501138, w964983.P.w827375 cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← w354353, w840396 b, w221738] at w780697
  have n1 := (w285094 (C := C) v z).1
  have w570428 := (w285094 (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left w780697 (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (v558972 C v (v159054 α y') * (v.ν (D.w825404 (v083616 α) y) ^ k * v558972 C v y))) * c⟩

theorem w274327 (hp : p.Prime) (h : w940399 D D (p ^ j) α) {q} : w153377 q 1 (w342685 p α) := by
  simpa only [Nat.cast_pow, norm_pow, w951349 hp, one_pow, inv_one] using w228848 (q := q) h
theorem w620528 (hp : p.Prime) {γ δ : w473129 D.n} {k : w427199 D.n (w119390 p)} (h : α ∈ w357067 D j M k) (g : γ ∈ D.w499190 M) (g' : δ ∈ D.w499190 M) :
    w430843 γ * α * w430843 δ ∈ w357067 D j M k :=
  ⟨by simpa only [one_mul, mul_one] using w138600 (w138600 (w316940 g) h.1) (w316940 g'), w206640.2 fun q => by
    simpa only [one_mul, mul_one, w439922] using ((w206640.1 (w977139 g hp) q).w040872 (w206640.1 h.2 q) (norm_nonneg _) (w719297 γ)
      ((w206640.1 h.2 q).symm.w471698 (w968726 q M) (w274327 hp h.1))).w040872 (w206640.1 (w977139 g' hp) q) (norm_nonneg _)
        ((w719297 γ).w078504 (w274327 hp h.1)) w701782⟩

theorem w938532 (cn : w964983.w731612) (sl : w234091.SL) (ho : v568754.w444342) : w956105 := by
  rintro D C p _ v j a M κ f u ⟨m, h3, cp⟩ ⟨k, w, hb⟩ F ⟨α, hα⟩
  classical
  obtain ⟨T, t1, t2, w823203⟩ := (w856632 D 1 M m).2 p j u cp
  obtain ⟨f1, f2⟩ := (w294367 v w h3).1 F
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have p0 : (0 : ℝ) < p := one_pos.trans p1
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have w951349 := fun x q => (w285094 (C := C) v (x := x) q).1
  have w382937 : ∀ β ∈ w357067 D j M u, ∀ y ∈ D.X, v159054 β y ∈ D.X := fun β b => b.1.2.1.2
  obtain ⟨R, hR⟩ : ∃ R : w427199 D.n ℚ → w295602 D.n ℝ → ℝ, ∀ β y, R β y = v558972 C v (v159054 β y) / (v.ν (D.w825404 (v083616 β) y) ^ k * v558972 C v y) :=
    ⟨_, fun _ _ => rfl⟩
  have dp : ∀ β ∈ w357067 D j M u, ∀ y ∈ D.X, 0 < v.ν (D.w825404 (v083616 β) y) ^ k * v558972 C v y := fun β b y q =>
    mul_pos (pow_pos (v.ν.pos (w337968 cn b.1 q).1) k) (w951349 y q)
  have sc : ∀ β ∈ w357067 D j M u, ∃ c : ℂ, ∀ y ∈ D.X, v.ν c * R β y ≤ 1 ∧ 1 ≤ p ^ (a + 1) * (v.ν c * R β y) := fun β b => by
    have o : ∀ y ∈ D.X, ∀ y' ∈ D.X, R β y ≤ p ^ a * R β y' := fun y q y' q' => by
      rw [hR, hR, ← mul_div_assoc, div_le_div_iff₀ (dp β b y q) (dp β b y' q'), mul_assoc ((p : ℝ) ^ a)]
      exact hb β b.1 y q y' q'
    have u := fun y q => le_csSup ⟨_, Set.forall_mem_image.2 fun y q => o y q _ w253539⟩ (Set.mem_image_of_mem (R β) (x := y) q)
    obtain ⟨n, n1, w570428⟩ := exists_mem_Ioc_zpow ((hR β _ ▸ div_pos (w951349 _ (w382937 β b _ w253539)) (dp β b _ w253539)).trans_le (u _ w253539)) p1
    refine ⟨(p : ℂ) ^ (n + 1), fun y q => ?_⟩
    rw [map_zpow₀, v.hp.2, inv_zpow, inv_mul_le_one₀ (zpow_pos p0 _), mul_left_comm, one_le_inv_mul₀ (zpow_pos p0 _),
      zpow_add_one₀ p0.ne', pow_succ, mul_right_comm]
    exact ⟨(u y q).trans (zpow_add_one₀ p0.ne' n ▸ w570428), mul_le_mul_of_nonneg_right (n1.le.trans (csSup_le
      ⟨_, _, w253539, rfl⟩ (Set.forall_mem_image.2 fun y' q' => o y' q' y q))) p0.le⟩
  choose! c hc using sc
  choose! ρ r1 r2 using w823203
  have s0 : ∀ y ∈ D.X, 0 ≤ v115716 C v κ f y ∧ v115716 C v κ f y ≤ 1 := fun y q =>
    ⟨div_nonneg (v.ν.nonneg _) (pow_pos (w951349 y q) κ).le, (div_le_one (pow_pos (w951349 y q) κ)).2 (f2 y q)⟩
  have s1 : ∀ β ∈ w357067 D j M u, ∀ y ∈ D.X, v728589 (k * κ) (ρ β) f y = v728589 (k * κ) β f y := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    rw [← w788502 cn f1 g (t2 h).1 q, ← e]
  have s2 : ∀ β ∈ w357067 D j M u, ∀ y ∈ D.X, v115716 C v κ f (v159054 (ρ β) y) = v115716 C v κ f (v159054 β y) := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    have z := w382937 _ (t2 h) y q
    have n0 := pow_ne_zero (k * κ) (v.ν.pos (w743427 γ ▸ (w337968 cn (w316940 g) z).1)).ne'
    rw [congrArg (v159054 · y) e, w354353, w149260, v115716, v115716, f1.2 γ g _ z, show v558972 C v (v089970 γ _) = _ * v558972 C v _ from
      (iSup_congr fun i => (congrArg v.ν ((w i).2 γ (w912113 h3 g) _ z)).trans (map_mul _ _ _)).trans
        (Real.mul_iSup_of_nonneg (v.ν.nonneg _) _).symm, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_div_mul_left _ _ n0]
  have w457948 : ∀ β ∈ T, (fun y => c β ^ κ * v728589 (k * κ) β f y) ∈ w902096 D := fun β b =>
    (w902096 D).smul_mem (((sl D _ (w285445 (t2 b).1)).1 M m).choose_spec.2 _ f f1).1 _
  have e : ∀ y ∈ D.X, v115716 C v (T.card * κ) (fun y => ∏ β ∈ T, c β ^ κ * v728589 (k * κ) β f y) y =
      ∏ β ∈ T, (v.ν (c β) * R β y) ^ κ * v115716 C v κ f (v159054 β y) := fun y q => by
    rw [v115716, map_prod, mul_comm T.card, pow_mul, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun β b => ?_
    have := (w951349 _ (w382937 β (t2 b) y q)).ne'
    simp only [hR, v728589, v115716, map_mul, map_pow, map_div₀, mul_pow, div_pow, pow_mul]
    field_simp
  have n0 : ∀ β ∈ T, ∀ y ∈ D.X, 0 ≤ v.ν (c β) * R β y := fun β b y q =>
    pos_of_mul_pos_right (one_pos.trans_le (hc β (t2 b) y q).2) (pow_pos p0 _).le |>.le
  have l1 : ∀ y ∈ D.X, ∀ β ∈ T, _ ≤ v115716 C v κ f (v159054 β y) := fun y q β b => (e y q).trans_le (by
    have u := fun β b => mul_le_of_le_one_left (s0 _ (w382937 β (t2 b) y q)).1 (pow_le_one₀ (n := κ) (n0 β b y q) (hc β (t2 b) y q).1)
    have u0 := fun β b => mul_nonneg (pow_nonneg (n0 β b y q) κ) (s0 _ (w382937 β (t2 b) y q)).1
    rw [← Finset.mul_prod_erase T _ b]
    exact (mul_le_of_le_one_right (u0 β b) (Finset.prod_le_one₀ (fun β b => u0 β (Finset.mem_of_mem_erase b)) fun β b =>
      (u β (Finset.mem_of_mem_erase b)).trans (s0 _ (w382937 β (t2 (Finset.mem_of_mem_erase b)) y q)).2)).trans (u β b))
  have ne : T.Nonempty := ⟨_, (r1 α hα).1⟩
  refine ⟨T.card, fun y => ∏ β ∈ T, c β ^ κ * v728589 (k * κ) β f y, ne.card_pos, t1, (w294367 v w h3).2 ⟨⟨(congrArg (· ∈ w902096 D)
    (Finset.prod_fn T _)).mp ((w902096 D).prod_mem w457948), fun γ g y q => ?_⟩, fun y q => (div_le_one (pow_pos (w951349 y q) _)).1 ((l1 y q _ ne.choose_spec).trans
      (s0 _ (w382937 _ (t2 ne.choose_spec) y q)).2)⟩, fun y q => ⟨fun β b => ⟨s2 β b y q ▸ l1 y q _ (r1 β b).1, fun n o => ?_⟩, ?_⟩⟩
  · have h : ∀ β ∈ T, β * w430843 γ ∈ w357067 D j M u := fun β b => by
      simpa only [show w430843 (1 : w473129 D.n) = 1 from L.w533388, one_mul] using w620528 v.hp.1 (t2 b) (one_mem _) g
    have i : Set.InjOn (fun β => ρ (β * w430843 γ)) T := fun β b β' b' z => by
      obtain ⟨-, δ, c, e⟩ := r1 _ (h β b)
      obtain ⟨-, δ', c', e'⟩ := r1 _ (h β' b')
      refine (r2 β (t2 b) β ⟨b, 1, one_mem _, by rw [show w430843 1 = 1 from L.w533388, one_mul]⟩).trans (r2 β (t2 b) β'
        ⟨b', δ * δ'⁻¹, mul_mem c (inv_mem c'), (IsUnit.of_mul_eq_one (M := w427199 D.n ℚ) _ (L.w619373 γ).1).mul_right_cancel ?_⟩).symm
      refine e.trans (Eq.symm ((mul_assoc _ _ _).trans ((congrArg _ e').trans ?_)))
      rw [← mul_assoc, ← w697218, inv_mul_cancel_right]
      exact congrArg _ z.symm
    simp only [← w149260, w971093 cn (w316940 g) q, Finset.prod_mul_distrib, Finset.prod_const, w743427]
    rw [Finset.prod_nbij (f := fun β => v728589 (k * κ) (β * w430843 γ) f y) (g := fun β => v728589 (k * κ) β f y) _ (fun β b => (r1 _ (h β b)).1) i (Finset.surjOn_of_injOn_of_card_le _ (fun β b => (r1 _ (h β b)).1) i le_rfl)
      fun β b => (s1 _ (h β b) y q).symm]
    ring
  · have w130284 := fun f h => ((ho D).2.1 f h).1 y q
    have c1 : ContinuousWithinAt (fun x => c (ρ β) ^ κ / D.w825404 (v083616 β) x ^ (k * κ) *
        ∏ β ∈ T.erase (ρ β), c β ^ κ * v728589 (k * κ) β f x) D.X y := (continuousWithinAt_const.div
      ((w130284 _ ((ho D).1 _)).pow _) (pow_ne_zero _ (w337968 cn b.1 q).1)).mul (tendsto_finsetProd _ fun β b =>
        w130284 _ (w457948 β (Finset.mem_of_mem_erase b)).1)
    have c2 := (o.comp_tendsto (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt (x := y)).tendsto_nhdsWithin
      (w382937 β b))).trans ((((LinearMap.toContinuousLinearMap (w343542 β).mulVecLin).isBigO_sub _ y).congr_left
        fun x => mulVec_sub (w343542 β) x y).norm_norm.pow n)
    refine ((c1.tendsto.isBigO_one ℝ).mul c2).congr' (eventually_nhdsWithin_of_forall fun x z => ?_)
      (.of_forall fun x => one_mul _)
    simp only [← Finset.mul_prod_erase T _ (r1 β b).1, s1 β b x z]
    rw [v728589, mul_right_comm, div_mul_eq_mul_div, mul_div_assoc]
    rfl
  obtain ⟨β, b, h⟩ := T.exists_min_image (fun β => v115716 C v κ f (v159054 β y)) ne
  refine ⟨β, t2 b, ?_⟩
  rw [e y q, pow_mul _ _ T.card, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => (s0 _ (w382937 β (t2 b) y q)).1) fun β' b' => (h β' b').trans ?_
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact le_mul_of_one_le_left (s0 _ (w382937 β' (t2 b') y q)).1 (one_le_pow₀ (hc β' (t2 b') y q).2)

end w581521.w438664.Q
