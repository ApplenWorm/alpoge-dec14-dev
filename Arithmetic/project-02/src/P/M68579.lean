import P.M83851
import P.M33319
import P.M74480
import P.M07836
import P.M26832

section

open w403962.v050459
namespace w595962

open Finset w277889

private theorem w674125 {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g =>
    ((List.range (t + 1)).map (f g)).sum).sum from
    w470174.w233243 (w470174.w223731 (by
      fun_prop) (w470174.w233243 (w470174.w223731 (by
        fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem w064598 (he : Computable e) (hC : Computable₂ C) :
    Computable (w910182 e) ∧ Computable (w039954 e C) := by
  obtain ⟨N, hN, w240417⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * w493923 x.1 :=
    ⟨_, by unfold w493923; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, w644468⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = w933826 x.1 x.2 (N x) :=
    ⟨_, by unfold w933826; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = w311484 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold w311484 w100696; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, w410163⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = w695650 (n x) :=
    ⟨_, by unfold w695650; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, w779527⟩ :
    ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = w987445 e (n x) (s x * d x + 1) :=
    ⟨_, (w974679.w931091 he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, w012213⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      w470174.w233243 (w470174.w223731
        (w470174.w580405 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, w784294⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = w149822 x.1 (N x) :=
    ⟨_, Computable₂.comp (f := w149822) (w993052.comp w931091) .fst hN,
      fun _ => rfl⟩
  refine ⟨w470174.w912365 (.const 2) (w470174.w910520
    (w674125 ?_)), w674125 ?_⟩
  · simp only [← w240417, ← w644468, ← en, w931695, ← w410163, ← w779527]
    fun_prop
  · simp only [← w240417, ← w644468, ← en, w660672, w119604, ← w410163, ← w779527, ← w012213, ← w784294]
    fun_prop

attribute [local irreducible] Computable w910182 w039954 in
theorem w980719 (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (w026530 e C) := by
  obtain ⟨hr, hB⟩ := w064598 he hC
  have hz : Computable w486558 := by
    unfold w486558 w100696
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := w470174.w749405 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := w470174.w760388 .fst k
  have a := w470174.w910520 (hz.comp (w470174.w760388 t
    (hr.comp t)))
  have p := w470174.w366488 (w470174.w912365 a k) .fst
  have step : Computable fun G => ((w497665 e C G)^[G + 1] (1, 1)).2 :=
    w470174.w028404 (w470174.w976327 (h := w497665 e C)
    ((w470174.w912365 (w470174.w912365 k k) a).pair
      (w470174.w912365 (w470174.w028404 .snd)
      (w470174.w760388 (w470174.w760388 (hB.comp t)
      (w470174.w912365 p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * w826592 (x.1 + x.2)) (by
    unfold w826592; fun_prop)

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open Matrix Module

theorem w427315 {t : ℕ} {K : w158202} [NumberField K] (A : w440208 K)
    (ht : w752377 A + finrank ℚ K ≤ t) :
      ∃ (Γ : _) (X : w544855 (8 * w752377 A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ w826592 t ∧
        {P : w620177 A | IsOfFinAddOrder P ∧ ∀ s : w115993 K,
          s • P = P}.encard ≤ X.v144756.encard := by
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : w456366 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨_, _, X, π, k⟩ :=
    w552837.w799215 (g := w752377 A) (w552837.w209709 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := w577414 (n := Fin (8 * w752377 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, w273849, -⟩ :=
    w814108.w512005 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, w244397, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have w376869 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := w693972 w600479
    (w552837.w209709 A) w376869
  obtain ⟨L, _, le₂, w468718, fix⟩ := w814108.w235671
    ((DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 (w552837.w209709 A))).comp
      (v243971 le₁)) fin
    ((w600479 _ (w552837.w209709 A) _ w376869).2.le.trans
      (Nat.pow_le_pow_right w376869.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((w309365 fin).imp fun S k γ => k (v243971 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.v452872 (le₁.trans le₂) fun γ => lift _ ⟨(fix (v243971 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, w502884, w512847⟩ := w159873 Y
  choose! a ha using k.w069986
  refine ⟨_, Z, w560821.1, w560821.2.trans (w468718.trans (Nat.mul_le_mul_left _ (w273849.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => w512847 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, w502884, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end w595962

end

namespace w595962

open Finset w277889

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def w613680 : Prop :=
  ∀ e C, w313156.w299671 e C → ∀ g d, w296817 g d (w026530 e C g d)

end w595962

section

open w403962.w732699
namespace w595962

open Matrix

theorem w544855.w300059 {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)}
    (X : w544855 g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.w948751 r) :
    ∃ p, X.w826904 p (w486558 t).factorial ∧
      ∀ y ∈ X.v144756, ∃ a, (w486558 t).factorial • y = (p a : w882018 (Fin g)) := by
  unfold w486558
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.w671784 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.w671784 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.w671784 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := w107566 g (2 * (r * k)) X.Ω H
    {G | w884518 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.w499241
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.v262091 hF).v563462 r₀).w836453 X.w499241 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show w100696 g (2 * (r * k)) ^ 2 ≤
      w100696 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold w100696
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (w100696 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (w100696 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.w988562) : a ∈ X.w201531 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.w201531 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.w201531 (r ^ 2)) :
    ∃ l, (c : ℝ) • (w940000 a - e (w940000 a)) = (k : ℝ) • w099752 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.w243562.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, w896139, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := w175901 (e := e) fun l => by
    obtain ⟨a, ha⟩ := w877994 (w545310 l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (w145018.2 ⟨l, ha⟩)))
    rw [show w940000 (k • a) = k • w940000 a from map_nsmul w313896 k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [w340534, w896139, w896139,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.w201531 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := w877994 (w545310 l)
    convert X.exponent b (w145018.2 ⟨l, hb⟩) using 1
    refine w034020 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul w313896 c _).trans (((congrArg _ (map_sub w313896 _ _)).trans hl).trans
      (map_nsmul w313896 k b).symm)
  replace range (a) : p a ∈ X.w201531 (r ^ 2) := by
    rw [← X.w243562, ← mem, hp, ← map_smul]
    exact range _
  have w591926 (a b : w882018 (Fin g)) :
    w040172 (w940000 a) (w940000 b) = w126535 a b := by
      simp [w040172, w126535, w940000, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => w034020 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← w591926, ← w591926, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => w416337 X.w499241 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.w959343 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end w595962

end
