import P.M96372
import P.M18722
import P.M03834
import P.M14432
import P.M74813
import P.M22267

section

open w403962.w864268 w403962.v724242 w403962.v050459 w403962.w814108
namespace w595962

open Matrix NumberField Module

theorem w480844 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : w725534 Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v050459 w403962.v227629 w403962.w732699
    w403962.w814108
namespace w595962

theorem w450381.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w450381 H Ω) (le : H ≤ H') :
    w450381 H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open Matrix Module NumberField

theorem w496306 {K L : w982096} [NumberField K] [NumberField L] {e ε g D n}
    (Y : w366926 K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : w558530 L, w913578 Y.Φ (v243971 le γ) 32) (hL : finrank ℚ L ≤ n ∧
      (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (w420516 : ∀ (w : w877358 L) (E : w922753 w) (γ : w558530 L), n < E.p →
      w171965 E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      w913578 Y.Φ (v243971 le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) →
        Prop} (hP : w024036 D n P) :
    ∃ Λ, P Λ ∧ w489685 Λ (v610481 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ :=
    w552837.w047423 (Φ := Y.Φ.comp (v243971 le)) Y.w457948 fun γ a _ o => by
    obtain ⟨c, q⟩ := w418408.w166097 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := w552837.w167776 Y.w457948 a
    refine ⟨c, fun c0 =>
      (w552837.w830156 Y.w457948).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b =>
        ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : w997497 B = g :=
    (b₁.w298663 (w552837.w830156 Y.w457948)).trans (by simp)
  obtain ⟨a⟩ := w594897 L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L w456366))
  obtain ⟨T, hT⟩ := b₁.w740060 (w552837.w830156 Y.w457948) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F,
    h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : w922753 w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.w522751 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p :=
      (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.w522751 _).1 ((w922753.w522751 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ :=
      b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _),
      y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (w420516 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by
    simp [fromCols_mulVec, w635763]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, w635763]; rfl) o⟩⟩

theorem w821443 (b n : ℕ) : w024036 b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ,
    w957564 Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c →
      ∃ (L : w982096) (_ : NumberField L) (z : w644027 (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ w814108.w032286 c ∧
        Real.log |(discr L : ℝ)| ≤ (w814108.w352827 (w814108.w032286 c) *
          (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, w024036 (w401342 b) (w871670 b n) P →
      ∃ Λ', P Λ' ∧ w489685 Λ' (v610481 (w102873 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : w456366 →+* ℂ, e.comp (algebraMap K w456366) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w456366 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w456366 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨_, _, X, π, k⟩ :=
    w552837.w799215 (g := w752377 A) (w552837.w209709 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, w094868, w158059, w204797⟩ :=
    w552837.w715895 (n := Fin (8 * w752377 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ :=
    w552837.w376594 k z.sg z₂ z₃ w158059 w094868 w204797 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker :=
    (w971646 K (w552837.w209709 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have w361913 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have w088624 : Q * N = 1 := w990474 (Λ := u.ker) w361913 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, w088624, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ w376869 hc hM => ?_, fun P hP =>
      ?_⟩
  · obtain ⟨S, out, size⟩ := w455671 K n
    obtain ⟨L, _, y, e, deg, w739387⟩ :=
      w459748 (hb.trans hc) (hA.trans hc) M₀ hM w376869
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by
        omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, w739387.trans (w275916 hK size).2⟩
  obtain ⟨φ', z', w384715⟩ := w062819 z
  have w313712 : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, w244397, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, w273849, w816915⟩ := w814108.w512005 (K := K) (by norm_num) w313712
  have w376869 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := w693972 w600479
    (w552837.w209709 A) w376869
  obtain ⟨K₂, _, le₂, w468718, w660804⟩ := w814108.w235671
    ((DistribMulAction.toAddMonoidEnd (w558530 K) (w316265 (w552837.w209709 A))).comp
      (v243971 le₁)) fin
    ((w600479 _ (w552837.w209709 A) _ w376869).2.le.trans
      (Nat.pow_le_pow_right w376869.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((w309365 fin).imp fun S k γ => k (v243971 le₁ γ))
  obtain ⟨Y, w976298, hY⟩ := w944022 z' (le₁.trans le₂) fun γ =>
    w384715 _ (z₁ _ ⟨(w660804 (v243971 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, w514597, w982306, w262473⟩ :=
    w814108.w235671 Y.Φ (w911634 h32).1
    ((w911634 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.w691979.cont _ h32)
  have deg : finrank ℚ L ≤ w401342 b := (w982306.trans (Nat.mul_le_mul_left _ (w468718.trans
    (Nat.mul_le_mul_left _ (w273849.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have w641148 : 32 * b + 2 ≤ w401342 b := le_add_self
  have w560527 {w : w877358 K} (E : w922753 w) (lt : n < E.p) {γ : w558530 K}
    (h : w171965 E.e 1 γ.1) (a : ℕ) (R : w316265 (w552837.w209709 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R :=
        good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.w522751 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := w455671 K n
  have w739387 := w825794 deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : w922753 w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j :=
      fun c => hf ((E.w522751 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := w816915 γ (w040510 E (fun d =>
      odd 4 (Int.natCast_dvd_natCast.1 ((E.w522751 _).1 d))) h w313712)
    have h₂ := (w660804 ⟨γ.1, h₁⟩).2 fun R => w560527 E (s₁ w hw F) h _ R (odd 3)
    exact (w262473 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (w560527 E (s₁ w hw F) h) _ (odd 5))
  exact w976298 ▸ w496306 Y w514597 (fun γ => (w262473 (v243971 w514597 γ)).1 γ.2)
    ⟨le_add_right (le_add_right deg),
    le_add_left (w146794 hK s₂ w739387)⟩ (le_trans (by omega) w641148) deg (fun w E γ lt h =>
      hY (v243971 w514597 γ) _ E.prime.out
        (w560527 (w := w877358.w980628 (E.e.comp (algebraMap K w456366))) ⟨E.p, E.e, fun _ =>
        Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module

theorem w611892 {a n b M : ℕ} (hM : M ≠ 0) (w376869 : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    w024036 a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g →
      ℂ)),
      w021954 W → (∀ z, z ∈ v610481 W ↔ T z ∈ Λ) →
        ∃ (L : w982096) (_ : NumberField L) (z : w644027 g M L), z.Ω = W ∧
        finrank ℚ L ≤ w814108.w032286 b ∧
          Real.log |(discr L : ℝ)| ≤ (w814108.w352827 (w814108.w032286 b) *
            (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW w502884
  obtain ⟨S, out, size⟩ := w455671 K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ :=
    w552837.w609087 (A := w552837.w209709 A) (g := w752377 A)
    (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((w502884 z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (w502884 _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, w739387⟩ :=
    w459748 (ha.trans hn) (hA.trans hn) hM hb w376869
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (k.w554820 one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.w472529 one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, w739387.trans (w275916 hK size).2⟩

theorem w202749.w019347 {g M c D Y : ℕ} {C : ℕ → ℕ} (h : w202749 g M C) {L : w982096}
    [NumberField L]
    (z : w644027 g M L) (hc : C (finrank ℚ L) ≤ c) (w739387 : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

end w595962

end
