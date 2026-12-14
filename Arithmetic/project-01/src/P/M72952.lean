import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M23316
import P.M27904
import P.M24090
import P.M05392
import P.M09020
import P.M77403
import P.M04378
import P.M73137

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w892023 w217432
noncomputable section
namespace w357067.K

section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r N : ℕ} {E : ℚ → k} {θ : w811617 n → k}
  {U : w811617 n →ₗ[ℚ] w811617 n}

theorem w182968 {a : w811617 n} {m : ℕ} (d : m ∣ N) (h : m • a ∈ w829584 n) : N • a ∈ w829584 n := by
  obtain ⟨t, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem w659744 (h : w702885 r E θ) (τ : RingAut k) (A : w239205.w140551 E θ τ N U)
    (u : ∀ l ∈ w829584 n, ∃ l' ∈ w829584 n, U l = l + 32 • l') (d : 4 ∣ N) {a : w811617 n} (ha : N • a ∈ w829584 n)
    (b : w529675 n 4) : τ (w972854 4 E θ a b) = w972854 4 E θ (U a) b := by
  have m := w136695.w454351 four_ne_zero b
  have m₁ : N • (4 • a) ∈ w829584 n := by
    rw [smul_comm]
    exact nsmul_mem ha 4
  have m₂ := w182968 d m
  obtain ⟨l, hl, e⟩ := u _ m
  have e' : U (w837989 b) = w837989 b + 8 • l := nsmul_right_injective four_ne_zero (by
    simp only [← map_nsmul, e, smul_add, smul_smul, Nat.reduceMul])
  obtain ⟨s, t, hs, ht⟩ := w663529.w901582 m hl
  rw [w972854, w972854, map_mul, (A.2 _ m₂).2 _ m₁, (A.2 _ (by rw [smul_add]; exact add_mem m₁ m₂)).1, map_add,
    e', ← add_assoc, map_nsmul, h.w443008 _ _ (nsmul_mem hl 8), ← mul_assoc, ← h.add,
    ← mul_one (E (w419095 (w837989 b) (4 • U a))), ← w136695.w289849 h (32 * t + s), ← h.add]
  congr 2
  generalize U a = x, w837989 b = y at hs ⊢
  push_cast
  rw [← hs, ← ht]
  simp only [w419095, ← Nat.cast_smul_eq_nsmul ℚ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm l.1 x.2, dotProduct_comm l.2 x.1]
  push_cast
  ring

theorem w595214 (h : w702885 r E θ) (z : N ≠ 0) {a : w811617 n} (ha : N • a ∈ w829584 n) :
    ∃ b : w529675 n N, θ a ^ (2 * N) = θ (w837989 b) ^ (2 * N) := by
  obtain ⟨b, hb⟩ := w938414.w831976 z ha
  obtain ⟨s, t, hs, ht⟩ := w663529.w901582 (w136695.w454351 z b) hb
  refine ⟨b, ?_⟩
  have := w136695.w883577 h (Finset.range (2 * N)) fun _ => (a - w837989 b).1 ⬝ᵥ (a - w837989 b).2 + w419095 (w837989 b) (a - w837989 b)
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  conv_lhs => rw [← add_sub_cancel (w837989 b) a, h.w443008 _ _ hb]
  rw [mul_pow, this]
  refine (congrArg (· * _) ((congrArg E ?_).trans (w136695.w289849 h (N * t + s)))).trans (one_mul _)
  push_cast
  rw [← hs, ← ht, w136695.w584172 (N • w837989 b), map_nsmul, LinearMap.smul_apply, ← w136695.w584172, nsmul_eq_mul]
  ring

end

section
variable {g : ℕ} {e : w340002 →+* ℂ} {E : ℚ → w340002} {L : w870640} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : w811617 (Fin g) → w340002}

theorem w708895 (h : w558391 e Ω c E θ) (a : w811617 (Fin g)) (b : w529675 (Fin g) 4) :
    w242173.K.v821038 4 Ω (v382633 a) b = c * e (w972854 4 E θ a b) := by
  rw [← w239205.T.w407663.w689758, w972854, w972854, map_mul, h.ex, h.w456816, mul_left_comm]

theorem w027213 (h : w558391 e Ω c E θ) {a a' : w811617 (Fin g)} {x : w340002}
    (p : w972854 4 E θ a = x • w972854 4 E θ a') : (a : w811617 (Fin g) ⧸ w829584 (Fin g)) = a' := by
  obtain ⟨l, hl⟩ := w239205.T.w407663.inj h.sg (a := v382633 a) (a' := v382633 a') (c := e x) (funext fun b => by
    rw [Pi.smul_apply, w708895 h, w708895 h, p, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      mul_left_comm])
  refine QuotientAddGroup.eq_iff_sub_mem.2 (w663529.w495393.2 ⟨l, ?_⟩)
  rw [← sub_eq_iff_eq_add'.2 hl]
  ext <;> simp [v382633]

theorem w470093 (h : w558391 e Ω c E θ) (k : ∀ (τ : v419327 L) (N : ℕ), N ≠ 0 → ∃ U, w239205.w140551 E θ τ.1 N U ∧
    ∀ l ∈ w829584 (Fin g), ∃ l' ∈ w829584 (Fin g), U l = l + 32 • l') :
    ∃ Φ : w696799 L (Fin g), J.w859874 E θ Φ ∧ v405338 E θ Φ := by
  have w517237 := w869264 h
  let P : v419327 L → w811617 (Fin g) → w811617 (Fin g) → Prop := fun τ a a' =>
    ∃ c : w340002, c ≠ 0 ∧ (fun b => τ.1 (w972854 4 E θ a b)) = c • w972854 4 E θ a'
  have one : ∀ τ a a' a'', P τ a a' → (P τ a a'' ↔ (a' : w811617 (Fin g) ⧸ w829584 (Fin g)) = a'') := by
    rintro τ a a' a'' ⟨x, x0, p⟩
    refine ⟨fun ⟨y, _, q⟩ => w027213 h (x := x⁻¹ * y) (by
      rw [mul_smul, ← q, p, inv_smul_smul₀ x0]), fun q => ?_⟩
    obtain ⟨y, w253539, q'⟩ := w682678.w443008 w517237 w517237 (a := a') (a' := a') (b := a') (b' := a'')
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (by simp) (QuotientAddGroup.eq_iff_sub_mem.1 q.symm)
    exact ⟨x * y, mul_ne_zero x0 w253539, by rw [p, q', mul_smul]⟩
  have w499190 : ∀ (τ : v419327 L) (N : ℕ), N ≠ 0 → ∃ U, w239205.w140551 E θ τ.1 N U ∧
      ∀ a, N • a ∈ w829584 _ → P τ a (U a) := fun τ N z => by
    obtain ⟨U, A, u⟩ := k τ (4 * N) (by omega)
    have up : ∀ {a : w811617 (Fin g)}, N • a ∈ w829584 _ → (4 * N) • a ∈ w829584 _ := w182968 (dvd_mul_left N 4)
    exact ⟨U, ⟨A.1, fun a ha => ⟨(A.2 a (up ha)).1, fun b hb => (A.2 a (up ha)).2 b (up hb)⟩⟩,
      fun a ha => ⟨1, one_ne_zero, funext fun b => by
        rw [one_smul]
        exact w659744 w517237.w178655 τ.1 A u (dvd_mul_right 4 N) (up ha) b⟩⟩
  choose f hf using fun (τ : v419327 L) (a : w811617 (Fin g)) => show ∃ a', P τ a a' by
    obtain ⟨m, m0, hm⟩ := w663529.w876982 a
    obtain ⟨U, -, u⟩ := w499190 τ m m0
    exact ⟨_, u a hm⟩
  have ex : ∀ τ : v419327 L, ∃ ψ : AddMonoid.End (w811617 (Fin g) ⧸ w829584 (Fin g)), ∀ a : w811617 (Fin g),
      ψ a = f τ a := fun τ => by
    refine ⟨QuotientAddGroup.lift (w829584 _) (AddMonoidHom.mk' (fun a => (f τ a : w811617 (Fin g) ⧸ w829584 (Fin g)))
      fun a b => ?_) fun l hl => ?_, fun a => rfl⟩
    · obtain ⟨m, m0, hm⟩ := w663529.w876982 a
      obtain ⟨m', m1, hm'⟩ := w663529.w876982 b
      obtain ⟨U, -, u⟩ := w499190 τ (m * m') (mul_ne_zero m0 m1)
      have ha := w182968 (dvd_mul_right m m') hm
      have hb := w182968 (dvd_mul_left m' m) hm'
      rw [(one _ _ _ _ (hf τ a)).1 (u a ha), (one _ _ _ _ (hf τ b)).1 (u b hb),
        (one _ _ _ _ (hf τ _)).1 (u (a + b) (by rw [smul_add]; exact add_mem ha hb)), map_add]
      rfl
    · obtain ⟨U, A, u⟩ := w499190 τ 1 one_ne_zero
      exact ((one _ _ _ _ (hf τ l)).1 (u l (by rwa [one_smul]))).trans
        ((QuotientAddGroup.eq_zero_iff _).2 (A.1 l hl))
  choose ψ hψ using ex
  have key : ∀ τ (a b : w811617 (Fin g)), ψ τ a = b ↔ P τ a b := fun τ a b => by
    rw [hψ, one _ _ _ _ (hf τ a)]
  let Φ : w696799 L (Fin g) :=
    { toFun := ψ
      map_one' := AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (key 1 a a).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      map_mul' := fun g g' => AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ψ g' a)
        obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (ψ g b)
        obtain ⟨μ, w310890, p⟩ := (key g' a b).1 hb.symm
        obtain ⟨ν, w095620, q⟩ := (key g b d).1 hd.symm
        refine ((key (g * g') a d).2 ⟨g.1 μ * ν, mul_ne_zero ((map_ne_zero g.1).2 w310890) w095620,
          funext fun i => ?_⟩).trans (hd.trans (congrArg (ψ g) hb))
        change g.1 (g'.1 _) = _
        have p' := congrFun p i
        have q' := congrFun q i
        simp only [Pi.smul_apply, smul_eq_mul] at p' q' ⊢
        rw [p', map_mul, q', mul_assoc] }
  refine ⟨Φ, ⟨fun τ N z => (w499190 τ N z).imp fun U u => ⟨u.1, fun a ha => (key τ _ _).2 (u.2 a ha)⟩,
    fun N z => ?_⟩, fun τ a a' p => (key τ a a').1 p⟩
  classical
  refine ⟨Finset.univ.image fun p : w529675 (Fin g) N × w529675 (Fin g) 4 => w972854 4 E θ (w837989 p.1) p.2,
    fun τ t y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨b, hb⟩ := w938414.w831976 z (c := a) ((QuotientAddGroup.eq_zero_iff _).1 hy)
  rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
  exact (key τ _ _).2 ⟨1, one_ne_zero, funext fun i => by
    rw [one_smul]
    exact t _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩)⟩

end

theorem w658547 : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (e : w340002 →+* ℂ) (E : ℚ → w340002) (L : w870640) [NumberField L] (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ)
    (y : w529675 (Fin g) (R g) → w340002), (∀ t, e (E t) = ex t) → E (1 / R g ^ 2) ∈ L → (∀ b, y b ∈ L) →
    w421579 Ω → (∀ b, w385834 Ω (v382633 (w837989 b)) = c * e (y b)) → ∃ (θ : w811617 (Fin g) → w340002) (Φ : w696799 L (Fin g)),
      w294945 E θ Φ ∧ w558391 e Ω c E θ ∧ v405338 E θ Φ ∧ ∀ b, θ (w837989 b) = y b := by
  obtain ⟨R, w229224, hR⟩ := v008408
  refine ⟨R, w229224, fun g => ⟨(hR g).1, (hR g).2.1, fun e E L _ Ω c y hE l₁ l₂ s hy => ?_⟩⟩
  obtain ⟨z, d, k⟩ := hR g
  have c0 : c ≠ 0 := fun c0 => s.w937067 (m := R g) (even_iff_two_dvd.2 ((by decide : 2 ∣ 8).trans d)) z
    (v382633 0) (funext fun b => by
      rw [← w239205.T.w407663.w689758, w972854, smul_zero, zero_add, hy, c0, zero_mul, mul_zero, Pi.zero_apply])
  have hy' : ∀ b, w385834 Ω (v382633 (w837989 b)) / c = e (y b) := fun b => by rw [hy, mul_div_cancel_left₀ _ c0]
  have h₁ : e (E (1 / R g ^ 2)) = ex (1 / R g ^ 2) := by rw [hE]; simp
  have tt := w603196 s one_ne_zero
  choose θ hθ using fun a : w811617 (Fin g) => show ∃ w, e w = w385834 Ω (v382633 a) / c by
    obtain ⟨m, m0, hm⟩ := w663529.w876982 a
    obtain ⟨w, hw⟩ : (w385834 Ω (v382633 a) / c) ^ (2 * m) ∈ e.range := by
      refine w221677 ((Set.finite_range
        fun b : w529675 (Fin g) m => (w385834 Ω (v382633 (w837989 b)) / c) ^ (2 * m)).subset ?_)
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨U, A, -⟩ := k Ω c σ s c0 (by rw [← h₁, hσ]) (fun b => by rw [hy', hσ]) m m0
      obtain ⟨b, hb⟩ := w595214 tt m0 (a := U a) (by rw [← map_nsmul]; exact A.1 _ hm)
      refine ⟨b, ?_⟩
      rw [map_pow, (A.2 a hm).1]
      simp only [div_pow, hb]
    refine w884367 e (IsAlgebraic.of_pow (n := 2 * m) (by omega) ?_)
    rw [← hw]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic w).algHom e.toRatAlgHom
  have w457948 : w558391 e Ω c E θ := ⟨s, hE, fun a => by rw [hθ, mul_div_cancel₀ _ c0]⟩
  have w445233 : ∀ b, θ (w837989 b) = y b := fun b => e.injective (by rw [hθ, hy'])
  have : Countable w340002 := Set.countable_univ_iff.1 ((Algebraic.countable ℚ w340002).mono fun x _ =>
    (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨Φ, lc, co⟩ := w470093 (L := L) w457948 fun τ N w314287 => by
    obtain ⟨σ, hσ⟩ := w242173.K.w240783 e (e.comp τ.1.toRingHom)
    replace hσ : ∀ x, σ (e x) = e (τ.1 x) := hσ
    obtain ⟨U, A, u⟩ := k Ω c σ s c0 (by rw [← h₁, hσ, τ.2 _ l₁])
      (fun b => by rw [hy', hσ, τ.2 _ (l₂ b)]) N w314287
    exact ⟨U, ⟨A.1, fun a ha => ⟨e.injective (by rw [← hσ, hθ, hθ]; exact (A.2 a ha).1),
      fun b hb => e.injective (by rw [← hσ, hE, hE]; exact (A.2 a ha).2 b hb)⟩⟩, u⟩
  choose m hm using fun b => show ∃ m, ∀ (p : ℕ) [Fact p.Prime] (ε : w340002 →+* PadicAlgCl p), m < p →
      y b ≠ 0 → ‖ε (y b)‖ = 1 by
    by_cases w253539 : y b = 0
    · exact ⟨0, fun _ _ _ _ n => absurd w253539 n⟩
    obtain ⟨m, hm⟩ := w554128.w095017 (M := L) (z := ⟨y b, l₂ b⟩) fun q => w253539 (congrArg Subtype.val q)
    exact ⟨m, fun p _ ε l _ => hm p l (ε.comp (algebraMap L w340002))⟩
  refine ⟨θ, Φ, J.w292961 w457948 c0 lc ⟨2 + ∑ b, m b, ?_⟩, w457948, co, w445233⟩
  rintro τ ⟨p, _, ε, l, f⟩ j x hx
  have u : ∀ b, y b ≠ 0 → ‖ε (y b)‖ = 1 := fun b => hm b p ε (by
    have := Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) (Finset.mem_univ b)
    omega)
  refine w420304 (w869264 w457948) co (by omega) d z (fun b => ?_) f j x hx
  obtain ⟨b', q, n⟩ := (w044580.w228561 h₁ d z ⟨c, Ω, c0, s, hy⟩ 0).1 b
  refine ⟨b', q, ?_⟩
  simp only [w445233]
  refine ⟨n, fun b'' => ?_⟩
  rw [u _ n]
  by_cases w253539 : y b'' = 0
  · simp [w253539]
  · exact (u _ w253539).le

end w357067.K

end
