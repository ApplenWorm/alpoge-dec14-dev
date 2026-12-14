import P.M60607
import P.M86570
import P.M52044
import P.M95308

namespace w595962.v240081

open w242173.K w242173.K.w561525 w123946 Matrix w544855

open private w884518.w108819 from P.M95308

namespace w581091

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ)

noncomputable def w712688 (a : V (Fin g)) : AddSubgroup (V (Fin g)) := AddSubgroup.zmultiples a ⊔ X.v610481

noncomputable def w269568 (r : ℕ) (a : V (Fin g)) : AddSubgroup (V (Fin g)) :=
  w673267 (S := {F | w463289 X.Ω X.lattice (r ^ 2) F}) (fun _ h => h.v651468) (w712688 X a)

variable {X}

theorem w465378 (ad : w851218) {σ : Γ} {u u' v v' : V (Fin g)} (hu : X.w581457 σ u u') (w573381 : X.w581457 σ v v') :
    X.w581457 σ (u + v) (u' + v') := by
  have h₀ := ad _ _ _ X σ _ _ _ _ w573381 w573381
  have h₁ := ad _ _ _ X σ _ _ _ _ h₀ w573381
  simpa using ad _ _ _ X σ _ _ _ _ hu h₁

theorem w434473 (un : w436331) (ad : w851218) {a : V (Fin g)} (fa : X.w847327 a) (σ : Γ) {m : V (Fin g)}
    (hm : m ∈ w712688 X a) : X.w581457 σ m m := by
  have h₀ : X.w581457 σ 0 0 := by simpa using ad _ _ _ X σ _ _ _ _ (fa σ) (fa σ)
  let T : AddSubgroup (V (Fin g)) :=
    { carrier := {u | X.w581457 σ u u}
      zero_mem' := h₀
      add_mem' := fun hu w573381 => w465378 ad hu w573381
      neg_mem' := fun hu => by simpa using ad _ _ _ X σ _ _ _ _ h₀ hu }
  have period {x} (hx : x ∈ X.v610481) : x ∈ T :=
    ((un _ _ _ X σ).1 0 0 x x h₀ (by simpa using hx)).2 (by simpa using hx)
  exact (sup_le (AddSubgroup.zmultiples_le.2 (fa σ)) fun _ => period) hm

theorem w971606 (ex : w024326) (un : w436331) (ad : w851218) {a : V (Fin g)} (fa : X.w847327 a)
    (r₀ : r ≠ 0) (hr : Even r) {σ : Γ} {y y' : V (Fin g)} (hy : y ∈ w269568 X r a) (h : X.w581457 σ y y') :
    y' ∈ w269568 X r a := by
  intro F hF x hz
  obtain ⟨G, hG, c⟩ := X.w863404 σ⁻¹ r₀ hr hF
  obtain ⟨x', hx⟩ := ex _ _ _ X σ⁻¹ x
  have zero_iff {u u' : V (Fin g)} (h : X.w581457 σ⁻¹ u u') : F u = 0 ↔ G u' = 0 := by
    obtain ⟨κ, w568087, hκ⟩ := h r r₀ hr
    rw [← (σ⁻¹ : Γ).1.map_eq_zero_iff, hκ F G hF hG c, mul_eq_zero, or_iff_right w568087]
  refine (zero_iff (w465378 ad hx ((un _ _ _ X σ).2.2 y y' h))).2 (hy G hG x' fun m hm => ?_)
  exact (zero_iff (w465378 ad hx (w434473 un ad fa σ⁻¹ hm))).1 (hz m hm)

theorem w136893 {F : V (Fin g) → ℂ} (r₀ : r ≠ 0) (hF : w463289 X.Ω X.lattice (r ^ 2) F) {a : V (Fin g)}
    (z : ∀ j : ℕ, F (j • a) = 0) {m : V (Fin g)} (hm : m ∈ w712688 X a) : F m = 0 := by
  have h₂ : w884518 (2 * k) X.Ω (r ^ 2) F := ⟨hF.1, fun l => by
    have e : ((2 * k : ℕ) : ℝ) • w502884 l = (k : ℝ) • w502884 ((2 : ℤ) • l) := by
      rw [w586524, smul_smul]
      push_cast
      ring_nf
    rw [e]
    exact (X.v262091 hF).period _⟩
  obtain ⟨_, ⟨n, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hm
  have w488112 := w884518.w108819 X.w499241 (even_two_mul k) (mul_ne_zero two_ne_zero X.ne_zero) h₂
    (pow_ne_zero 2 r₀) z n
  have t := congrFun (hF.2 b hb) (n • a)
  rw [w488112, v159054] at t
  exact (mul_eq_zero.1 t).resolve_left (w714227 _)

end w581091

theorem w094697 : w024326 → w436331 → w851218 → w581091 := by
  intro ex un ad g k Γ X r t a ht r₀ hr fa w408590
  obtain ⟨F₀, hF₀, z₀, w977436⟩ : ∃ F, w463289 X.Ω X.lattice (r ^ 2) F ∧ (∀ j : ℕ, F (j • a) = 0) ∧ F ≠ 0 := by
    simpa [w141148] using w408590
  unfold w486558
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H₀ := w581091.w269568 X r a
  let H := H₀.comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (b) : (2 * r : ℝ) • b ∈ H ↔ b ∈ H₀ := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • b ∈ H₀ ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := w107566 g (2 * (r * k)) X.Ω H
    {G | w884518 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.w499241
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.v262091 hF).v563462 r₀).w836453 X.w499241 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun b hb => mul_eq_zero_of_left (hb F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show w100696 g (2 * (r * k)) ^ 2 ≤
      w100696 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold w100696
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (w100696 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (w100696 t _ ^ 2).factorial = c at hd c₀ ⊢
  have w158734 {b} (hb : b ∈ w581091.w712688 X a) : b ∈ H₀ := fun _ _ _ z => z b hb
  have period {b} (hb : b ∈ X.lattice) : v382633 b ∈ H₀ := w158734 (AddSubgroup.mem_sup_right ⟨b, hb, rfl⟩)
  replace index {y} (hy : y ∈ H₀) : ∃ l, (c : ℝ) • (y - e y) = (k : ℝ) • w502884 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 hy)
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, w586524, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := w175901 (e := e) fun l => by
    obtain ⟨b, hb⟩ := w663529.w831424 (w103710 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent b (w663529.w495393.2 ⟨l, hb⟩)))
    rw [show v382633 (k • b) = k • v382633 b from map_nsmul w313896 k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [w240570, w586524, w586524, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  have w153860 {b : w811617 (Fin g)} (hb : v382633 b ∈ H₀) : c • b - p (c • b) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index hb
    obtain ⟨b', hb'⟩ := w663529.w831424 (w103710 l)
    convert X.exponent b' (w663529.w495393.2 ⟨l, hb'⟩) using 1
    refine w663529.w055114 ?_
    rw [← hp, ← hb', Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul w313896 c _).trans (((congrArg _ (map_sub w313896 _ _)).trans hl).trans
      (map_nsmul w313896 k b').symm)
  have range' (x) : e x ∈ H₀ := (mem _).1 (by rw [← map_smul]; exact range _)
  have w907805 (b) : v382633 (p b) ∈ H₀ := by rw [hp]; exact range' _
  have w050415 {b b' : w811617 (Fin g)} (σ : Γ) (hb : v382633 b ∈ H₀) (h : X.action σ b = b') : v382633 b' ∈ H₀ :=
    w581091.w971606 ex un ad fa r₀ hr hb ((un _ _ _ X σ).2.1 b b' h)
  have w591926 (b b' : w811617 (Fin g)) : sym (v382633 b) (v382633 b') = w419095 b b' := by simp [sym, w419095, v382633, dotProduct]
  refine ⟨p, e, ⟨he.linear.imp fun A hA b => by rw [hp, hA], fun b b' => ?_, fun b => w663529.w055114 ?_, ?_,
    fun l hl => ?_, fun σ b => ?_⟩, hp, c • a, ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← w591926, ← w591926, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine w977436 (w416337 X.w499241 hF₀.1 fun b => ?_)
    simpa using w907805 b F₀ hF₀ 0 fun m hm => by simpa using w581091.w136893 r₀ hF₀ z₀ hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (w153860 (period hl))
  · obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • b)))
    refine ⟨c • b₀, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (w153860 (w050415 σ (w907805 _) hb₀.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb₀, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨l, hl⟩ := index (w158734 (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a)))
    obtain ⟨b, hb⟩ := w663529.w831424 (w103710 l)
    refine w544855.w030019.2 ⟨k • b, X.exponent b (w663529.w495393.2 ⟨l, hb⟩), ?_⟩
    rw [show v382633 (k • b) = k • v382633 b from map_nsmul w313896 k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← hl, map_nsmul,
      smul_sub, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end w595962.v240081
