import P.M17088
import P.M74774
import P.M35008
import P.M88826
import P.M30758
import P.M43739

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M L : w870640} [NumberField K] [NumberField M] [NumberField L] {A : w589644 K} {e : w340002 →+* ℂ}
  {ε : ℚ → w340002} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)}

theorem w265173.v008408 (z : w265173 X π W φ l) :
    ∃ c θ, w558391 e W c ε θ ∧ ∀ γ : v419327 K, w925012 ε π φ γ → ∀ N : ℕ, N ≠ 0 → ∃ U, w239205.w140551 ε θ γ.1 N U ∧
      ∀ a, N • a ∈ w123946.w829584 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.w774495
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ : ∃ (d : ℂ) (G : w811617 n → w340002), ∀ a, w385834 W (v382633 a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.v588094 s X.w457948
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := w335630 ⟨s, X.w457948.ex, y2⟩ 0
  have w747348 := w938414.w454351 two_ne_zero β
  generalize w837989 β = b at w747348 hβ
  have w586492 : G b ≠ 0 := fun z => hβ (by simp [w743585, z])
  obtain ⟨c, θ, w457948, w507880⟩ : ∃ c θ, w558391 e W c ε θ ∧ θ b = 1 := ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.w457948.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ w586492]⟩, div_self w586492⟩
  have c0 := left_ne_zero_of_mul (w335630 w457948 0).choose_spec
  have t' : w702885 2 ε θ := w702885.v074346 e.injective (RingHom.id _) c0 (by
    convert w603196 s two_ne_zero using 2
    exacts [w457948.ex _, (w457948.w456816 _).symm])
  obtain ⟨R, r₁, r₂⟩ := w930677 iso s X.w457948.sg
  refine ⟨c, θ, w457948, fun γ ⟨f, k, w450000, hk⟩ N w314287 => ?_⟩
  have : Countable w340002 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ w340002).trans (by simp))
  obtain ⟨σ, hσ⟩ := w242173.K.w240783 e (e.comp (γ.1 : w340002 →+* w340002))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.w788783 f
  have w702372 := iso.ne
  obtain ⟨J, w513829⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [w513829]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ w123946.w829584 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ w123946.w829584 _, U' a ∈ w123946.w829584 _ := fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have w410163 := w688526 t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ w123946.w829584 _ → ∀ a', J • a' ∈ w123946.w829584 _ → γ.1 (ε (w419095 a a')) = ε (w419095 (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), w410163, w410163, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := w001332 U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have w072722 : ∀ x, ∃ a ∈ w123946.w829584 n, v382633 a = w502884 x := fun x =>
    (w663529.w831424 (w561525.w103710 x)).imp fun a k => ⟨w663529.w495393.2 ⟨x, k⟩, k⟩
  have w903079 : 16 * l ∣ J := w513829 ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := w878712.v537254 (σ := σ) (m := 16 * l) s s ⟨8 * l, by ring⟩ (r₂ _ X.w457948.sg.w499379).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := w335630 X.w457948 0
      obtain ⟨a, ha⟩ := z.w069986 fun _ => w837989 β
      refine Function.ne_iff.2 ⟨v382633 a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.w457948.w456816]
      intro o
      refine k ?_
      rw [w743585, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := w072722 x
      rw [← q, ← w187678]
      refine (r₂ _ X.w457948.sg.w499379).2 _ fun i => ?_
      obtain ⟨y, p⟩ := w663529.w495393.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by ring, mul_smul, w187678, mul_smul, p]
      exact w145312 X.w457948.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := w072722 x
      rw [← q, ← w187678]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((w123946.w829584 _).comap (nsmulAddMonoidHom J)).map w877286.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := w072722 x
      obtain ⟨a, rfl⟩ := w547089 two_ne_zero a
      obtain ⟨y, p⟩ := w663529.w495393.1 (fx a (w938414.up (by decide) m))
      refine ⟨y, ?_⟩
      rw [w561525.w240570, w561525.w586524, ← p, ← q, Int.cast_ofNat, ← Nat.cast_ofNat (R := ℝ), ← w187678,
        ← w715514, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := w072722 x
      obtain ⟨a', m', q'⟩ := w072722 x'
      obtain ⟨a, rfl⟩ := w547089 m0 a
      rw [← q, ← q', ← w187678] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (w663529.w055114 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ := w663529.w495393.1 (w255456 (a := a) fun w n => by
        obtain ⟨j, hj⟩ := w938414.w622947 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (w938414.up w903079 m) w (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), w136695.w289849 t', map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := w431108 (r := (w419095 a w : ℚ)) (by
          rw [← map_one e, ← u, w457948.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, w187678, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, w385834 X.Ω (R i (v382633 a))) = _ * ∏ i, F (R i (V' (v382633 a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.w457948.w456816, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (ex (sym (v382633 a) (v382633 a'))) = ex (sym (V' (v382633 a)) (V' (v382633 a')))
      rw [hV, hV, w134848, w134848, Complex.ofReal_ratCast, Complex.ofReal_ratCast, ← w457948.ex, ← w457948.ex,
        hσ, sg a m a' m'])
    (fun x => (w072722 x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨w837989 β, w938414.up w903079 (w938414.w454351 m0 β), w736523 β⟩
  have key : ∀ a, J • a ∈ w123946.w829584 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) := fun a m => by
    have : σ (w385834 W (v382633 a)) = d' * w385834 W (V' (v382633 a)) := hd _ ⟨a, m, rfl⟩
    rwa [hV, w457948.w456816, w457948.w456816, map_mul, hσ, ← mul_assoc] at this
  have w450000 := key b (w938414.up (Dvd.dvd.trans ⟨8 * l, by ring⟩ w903079) w747348)
  obtain ⟨w, w247127, w187560, w850106⟩ := w286834 t' two_ne_zero fx w747348
  rw [w187560, t'.w443008 b w w247127, w850106, w507880, one_mul, map_one, map_one, mul_one, mul_one] at w450000
  have up : ∀ {a : w811617 n}, N • a ∈ w123946.w829584 _ → J • a ∈ w123946.w829584 _ := w938414.up (w513829 ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), w450000]

end w357067.w664428

end
