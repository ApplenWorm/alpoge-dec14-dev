import P.M60607
import P.M86570
import P.M46926
import P.M82381
import P.M15100

namespace w595962.v240081

namespace w138543

open w242173.K w123946 w892023 w217432 w357067 w357067.K w357067.K.w997872 Matrix Polynomial

theorem w539660 (e : w340002 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ z, e z = x := by
  have q₀ : minpoly ℚ x ≠ 0 := minpoly.ne_zero h.isIntegral
  set P := (minpoly ℚ x).map (algebraMap ℚ w340002)
  have sp : P.Splits := IsAlgClosed.splits P
  have he : e.comp (algebraMap ℚ w340002) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have ne : P.map e ≠ 0 := by
    rw [Polynomial.map_map, he]
    exact Polynomial.map_ne_zero q₀
  have hx : x ∈ (P.map e).roots := by
    rw [mem_roots ne, Polynomial.map_map, he, IsRoot, eval_map, ← aeval_def, minpoly.aeval]
  rw [sp.roots_map_of_ne_zero ne, Multiset.mem_map] at hx
  obtain ⟨z, -, hz⟩ := hx
  exact ⟨z, hz⟩

theorem w163248 {g : ℕ} (a : w811617 (Fin g)) : ∃ (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)), M ≠ 0 ∧ 2 ∣ M ∧
    v382633 a = w595962.v422919 M l := by
  obtain ⟨m, m₀, hm⟩ := w663529.w876982 a
  obtain ⟨z, hz⟩ := w136695.w230604.1 hm
  refine ⟨2 * m, 2 • z, by positivity, dvd_mul_right 2 m, ?_⟩
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have h1 (i) : (m : ℚ) * a.1 i = z.1 i := by simpa [w136695.w662402] using congrFun (congrArg Prod.fst hz) i
  have h2 (i) : (m : ℚ) * a.2 i = z.2 i := by simpa [w136695.w662402] using congrFun (congrArg Prod.snd hz) i
  ext i
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h1 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [v382633, w595962.v422919, w502884, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h2 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [v382633, w595962.v422919, w502884, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp

theorem w243411 {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (e : w340002 →+* ℂ) {κ : ℂ} (w568087 : κ ≠ 0)
    (alg : ∀ b, IsAlgebraic ℚ (w071700 8 Ω b / κ)) : ∃ (E : ℚ → w340002) (θ : w811617 (Fin g) → w340002), w558391 e Ω κ E θ := by
  choose E hE using fun t : ℚ => w539660 e (w561525.w683075 t)
  have (a : w811617 (Fin g)) : ∃ z, e z = w385834 Ω (v382633 a) / κ := by
    refine w539660 e ?_
    obtain ⟨M, l, M₀, two, hl⟩ := w163248 a
    have := w571688 (N := 1) h w568087 alg M₀ two (one_dvd M) l 0
    have e0 : v749107 (0 : w529675 (Fin g) 1) = 0 := by ext <;> simp [v749107]
    rw [w668848 h.1, v159054, e0, add_zero, ← hl] at this
    simpa [sym, w242173.K.ex] using this
  choose θ hθ using this
  exact ⟨E, θ, ⟨h, hE, fun a => by rw [hθ, mul_div_cancel₀ _ w568087]⟩⟩

section Reduction

variable {g : ℕ} {e : w340002 →+* ℂ} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ} {E : ℚ → w340002} {θ : w811617 (Fin g) → w340002}
  {p : ℕ} [Fact p.Prime] {ε : w340002 →+* PadicAlgCl p}

theorem w476617 (w457948 : w558391 e Ω c E θ) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (w763354 : 8 ∣ r)
    (u : w161820 ε fun b : w529675 (Fin g) r => θ (w837989 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : w811617 (Fin g) → F), w392597 E' θ' ∧ w359708 2 θ' ∧
      w841992 E' ∧ ∀ (γ : RingAut w340002) (w : w340002) (a a' : w811617 (Fin g)), w963085 ε 1 γ →
        (∀ b, γ (w972854 4 E θ a b) = w * w972854 4 E θ a' b) → ∃ c, ∀ b, w972854 4 E' θ' a b = c * w972854 4 E' θ' a' b := by
  have h := w869264 w457948
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w663529.v485645 ε
  obtain ⟨m, ϑ, m0, hθ, w794211⟩ := w032864 hR hρ t h w763354 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (w295732 h s).le⟩
  have k := w244520 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := w191815 (F := F) t
  have s := k.v657442 t' w763354 r₀ w794211
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : w392597 (fun s => ε (E s)) fun a => ε (ϑ a) := w244520 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : w529675 (Fin g) 4, ε (ϑ (a + w837989 b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (w457948.sg.w937067 (m := 4) (by decide) four_ne_zero (v382633 ((4 : ℚ)⁻¹ • a)))
    rw [w173335.w038077 w457948, w972854, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := w308992 k t' s fun a => by
    obtain ⟨b, o⟩ := w742244 k' two (w295732 h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun n hn => ?_, fun γ y a a' f hy => ?_⟩
  · have n0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have : NeZero (n : F) := ⟨hn⟩
    have p1 : IsPrimitiveRoot (w (2 / n)) n := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp n n0 using 1
      change e (E _) = _
      rw [w457948.ex, w242173.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero n0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : w811617 (Fin g) → w529675 (Fin g) 4 → R,
      (∀ a b, w972854 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, w972854 4 E θ a b = m * x a b :=
    ⟨fun a b => w (w419095 (w837989 b) (4 • a)) * ϑ (4 • a + w837989 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [w972854, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  let τ : v419327 (⊥ : w870640) := ⟨γ, fun z hz => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hz
    exact RingHom.congr_fun (RingHom.ext_rat ((γ : w340002 →+* w340002).comp (algebraMap ℚ w340002)) (algebraMap ℚ w340002)) q⟩
  simp only [v]
  refine (w388169 hR hρ one_ne_zero (τ := τ) f (κ := y * m / γ m) (fun b => ?_)
    (by simpa only [v] using w020192 k s' a) (by simpa only [v] using w020192 k s' a')).imp
    fun _ o b => (pow_one _).symm.trans (o.2 b)
  have := hy b
  rw [v', v', map_mul] at this
  change γ _ = _
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero γ).2 m0), mul_comm, this, mul_assoc]

end Reduction

end w138543

open w242173.K w123946 w892023 w217432 w357067 w357067.K w138543 in
theorem w121663 : w138543 := by
  intro g p _ Ω e ι y σ γ a a' n κ h t hy hl hσ f hn hna hκ
  obtain ⟨c, c₀, hc⟩ := hy
  have hcb (b : w529675 (Fin g) 8) : w071700 8 Ω b = c * e (y b) := congrFun hc b
  have alg (b) : IsAlgebraic ℚ (w071700 8 Ω b / c) := by
    rw [hcb, mul_div_cancel_left₀ _ c₀]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y b)).algHom e.toRatAlgHom
  obtain ⟨E, θ, w457948⟩ := w138543.w243411 h e c₀ alg
  have w517237 := w869264 w457948
  have w485553 (b : w529675 (Fin g) 8) : v382633 (w837989 b) = v749107 b := by
    ext i <;> simp [v382633, w837989, v749107]
  have w319015 (b : w529675 (Fin g) 8) : θ (w837989 b) = y b := by
    refine e.injective (mul_left_cancel₀ c₀ ?_)
    rw [← w457948.w456816, w485553, ← hcb, w071700]
  have w113447 : w161820 ι fun b : w529675 (Fin g) 8 => θ (w837989 b) := fun b => by
    obtain ⟨b₄, o⟩ := Function.ne_iff.1
      (w457948.sg.w937067 (m := 4) (by decide) four_ne_zero (v382633 ((4 : ℚ)⁻¹ • w837989 b)))
    rw [w173335.w038077 w457948, w972854, show 4 • (4 : ℚ)⁻¹ • w837989 b = w837989 b by module] at o
    have o' : θ (w837989 b + w837989 b₄) ≠ 0 := fun z => o (by rw [z, mul_zero, map_zero, mul_zero]; rfl)
    obtain ⟨d, hd⟩ := w938414.w831976 (by norm_num : (8 : ℕ) ≠ 0) (c := w837989 b + w837989 b₄) (by
      rw [smul_add]
      refine add_mem (w136695.w454351 (by norm_num) b) ?_
      rw [show (8 : ℕ) = 2 * 4 from rfl, mul_smul]
      exact nsmul_mem (w136695.w454351 four_ne_zero b₄) 2)
    have hper := w517237.w178655.w443008 (w837989 d) _ hd
    rw [add_sub_cancel] at hper
    have d₀ : θ (w837989 d) ≠ 0 := fun z => o' (by rw [hper, z, mul_zero])
    refine ⟨d, ?_, d₀, fun b' => ?_⟩
    · have : 4 • (w837989 d - w837989 b) = 4 • w837989 b₄ - 4 • (w837989 b + w837989 b₄ - w837989 d) := by module
      rw [this]
      exact sub_mem (w136695.w454351 four_ne_zero b₄) (nsmul_mem hd 4)
    · show ‖ι (θ (w837989 b'))‖ ≤ ‖ι (θ (w837989 d))‖
      rw [w319015, w319015]
      by_cases z : y b' = 0
      · simp [z]
      · exact (hl b' d z (w319015 d ▸ d₀)).le
  obtain ⟨F, _, _, E', θ', w277163, w609610, prim', red⟩ := w138543.w476617 w457948 t (r := 8) (by norm_num) dvd_rfl w113447
  have w384715 (x : w811617 (Fin g)) (b : w529675 (Fin g) 4) : w871485 4 Ω b (v382633 x) = c * e (w972854 4 E θ x b) := by
    rw [← w173335.w038077 w457948]
    rw [w871485, w668848 h.1]
    rfl
  have key (b) : σ c * e (γ (w972854 4 E θ a b)) = κ * c * e (w972854 4 E θ a' b) := by
    have := congrFun hκ b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, w384715] at this
    rw [map_mul, hσ] at this
    rw [this, mul_assoc]
  have w390176 : σ c ≠ 0 := (map_ne_zero σ).2 c₀
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, w972854 4 E θ a' b₀ ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (w457948.sg.w937067 (m := 4) (by decide) four_ne_zero (v382633 a'))
    refine ⟨b, fun z => o ?_⟩
    rw [w173335.w038077 w457948, z, map_zero, mul_zero, Pi.zero_apply]
  have e₀ : e (w972854 4 E θ a' b₀) ≠ 0 := (map_ne_zero e).2 hb₀
  have hw (b) : γ (w972854 4 E θ a b) = γ (w972854 4 E θ a b₀) / w972854 4 E θ a' b₀ * w972854 4 E θ a' b := by
    refine e.injective ?_
    rw [map_mul, map_div₀, div_mul_eq_mul_div, eq_div_iff e₀]
    refine mul_left_cancel₀ w390176 ?_
    linear_combination e (w972854 4 E θ a' b₀) * key b - e (w972854 4 E θ a' b) * key b₀
  obtain ⟨c', hc'⟩ := red γ _ a a' f hw
  have z : (n : F) ≠ 0 := fun h0 => hn ((CharP.cast_eq_zero_iff F p n).1 h0)
  have o : n • ((a : w811617 (Fin g) ⧸ w829584 (Fin g)) - a') = 0 := by
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hna
  exact QuotientAddGroup.eq_iff_sub_mem.1
    (w997872.inj w277163 (w191815 (F := F) t) w609610 prim' z o (c := c') (funext fun b => hc' b))

end w595962.v240081
