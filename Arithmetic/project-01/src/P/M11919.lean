import P.M51755
import P.M29779
import P.M69945
import P.M42683
import P.M85304
import P.M98207

namespace w595962

theorem w450381.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w450381 H Ω) (le : H ≤ H') : w450381 H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open w814108 w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 NumberField

theorem w496306 {K L : w870640} [NumberField K] [NumberField L] {e ε g D n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : v419327 L, w073952 Y.Φ (w217432.v163401 le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (w420516 : ∀ (w : w793557 L) (E : v200799 w) (γ : v419327 L), n < E.p → w963085 E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      w073952 Y.Φ (w217432.v163401 le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : w024036 D n P) :
    ∃ Λ, P Λ ∧ w489685 Λ (v610481 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := w173335.w493826 (Φ := Y.Φ.comp (w217432.v163401 le)) Y.w457948 fun γ a _ o => by
    obtain ⟨c, q⟩ := w664428.w098012 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := w173335.w963072 Y.w457948 a
    refine ⟨c, fun c0 => (w173335.tor Y.w457948).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : v790910.dim B = g := (b₁.dim (w173335.tor Y.w457948)).trans (by simp)
  obtain ⟨a⟩ := w674088 L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L w340002))
  obtain ⟨T, hT⟩ := b₁.exp (w173335.tor Y.w457948) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : v200799 w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.w093269 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.w093269 _).1 ((v200799.w093269 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (w420516 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, w242173.K.w443008]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, w242173.K.w443008]; rfl) o⟩⟩

def w871670 (b n : ℕ) : ℕ := w401342 b + n + 3 ^ (w352827 (w401342 b) * (n * n.factorial + n + 1))

theorem w821443 (b n : ℕ) : w024036 b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, w957564 Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c → ∃ (L : w870640) (_ : NumberField L) (z : w644027 (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ w032286 c ∧
        Real.log |(discr L : ℝ)| ≤ (w352827 (w032286 c) * (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, w024036 (w401342 b) (w871670 b n) P →
      ∃ Λ', P Λ' ∧ w489685 Λ' (v610481 (w102873 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, π, k⟩ := w043553 (g := w807688.dim A) (w321856 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, w094868, w158059, w204797⟩ := w188078 (n := Fin (8 * w807688.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := w206168 k z.sg z₂ z₃ w158059 w094868 w204797 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (w413205 K (w321856 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have w361913 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have w088624 : Q * N = 1 := w990474 (Λ := u.ker) w361913 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, w088624, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ w376869 hc hM => ?_, fun P hP => ?_⟩
  · obtain ⟨S, out, size⟩ := w455671 K n
    obtain ⟨L, _, y, e, deg, w739387⟩ := w360514 (hb.trans hc) (hA.trans hc) M₀ hM w376869
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, w739387.trans (w275916 hK size).2⟩
  obtain ⟨φ', z', w384715⟩ := w062819 z
  have w313712 : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, w273849, w816915⟩ := w512005 (K := K) (by norm_num) w313712
  have w376869 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := w209888.w115726 w123946.v490912 (w321856 A) w376869
  obtain ⟨K₂, _, le₂, w468718, w660804⟩ := w235671
    ((DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 (w321856 A))).comp (w217432.v163401 le₁)) fin
    ((w123946.v490912 _ (w321856 A) _ w376869).2.le.trans (Nat.pow_le_pow_right w376869.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((w209888.w962414 fin).imp fun S k γ => k (w217432.v163401 le₁ γ))
  obtain ⟨Y, w976298, hY⟩ := w144128 z' (le₁.trans le₂) fun γ =>
    w384715 _ (z₁ _ ⟨(w660804 (w217432.v163401 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, w514597, w982306, w262473⟩ := w235671 Y.Φ (w634685 h32).1 ((w634685 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.w691979.cont _ h32)
  have deg : finrank ℚ L ≤ w401342 b := (w982306.trans (Nat.mul_le_mul_left _ (w468718.trans
    (Nat.mul_le_mul_left _ (w273849.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have w641148 : 32 * b + 2 ≤ w401342 b := le_add_self
  have w560527 {w : w793557 K} (E : v200799 w) (lt : n < E.p) {γ : v419327 K} (h : w963085 E.e 1 γ.1) (a : ℕ) (R : v790910.w207321 (w321856 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.w093269 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := w455671 K n
  have w739387 := w334835 deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : v200799 w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.w093269 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := w816915 γ (v297605.w250224 E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.w093269 _).1 d))) h w313712)
    have h₂ := (w660804 ⟨γ.1, h₁⟩).2 fun R => w560527 E (s₁ w hw F) h _ R (odd 3)
    exact (w262473 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (w560527 E (s₁ w hw F) h) _ (odd 5))
  exact w976298 ▸ w496306 Y w514597 (fun γ => (w262473 (w217432.v163401 w514597 γ)).1 γ.2) ⟨le_add_right (le_add_right deg),
    le_add_left (w146794 hK s₂ w739387)⟩ (le_trans (by omega) w641148) deg (fun w E γ lt h =>
      hY (w217432.v163401 w514597 γ) _ E.prime.out (w560527 (w := w711555.v113605 (E.e.comp (algebraMap K w340002))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module w814108 w217432 w357067 w357067.w664428 w892023

theorem w611892 {a n b M : ℕ} (hM : M ≠ 0) (w376869 : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    w024036 a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      w242173.K.w421579 W → (∀ z, z ∈ v610481 W ↔ T z ∈ Λ) → ∃ (L : w870640) (_ : NumberField L) (z : w644027 g M L), z.Ω = W ∧
        finrank ℚ L ≤ w032286 b ∧
          Real.log |(discr L : ℝ)| ≤ (w352827 (w032286 b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW w502884
  obtain ⟨S, out, size⟩ := w455671 K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((w502884 z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (w502884 _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, w739387⟩ := w360514 (ha.trans hn) (hA.trans hn) hM hb w376869
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.v482476 one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.w384715 one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, w739387.trans (w275916 hK size).2⟩

theorem w202749.w019347 {g M c D Y : ℕ} {C : ℕ → ℕ} (h : w202749 g M C) {L : w870640} [NumberField L]
    (z : w644027 g M L) (hc : C (finrank ℚ L) ≤ c) (w739387 : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

theorem w222939 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w528229 M C) (level : ∀ g, w586307 g ∣ M g) (b : ℕ) :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, w024036 b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
      w957564 Λ Ω ∧ w450381 (H n) Ω ∧ w836993 (w382696 Ω) j ∧ w687449 j (-J _ ℤ) (H n) := by
  obtain ⟨S, hS, s⟩ := v343273
  obtain ⟨m, hm⟩ := ((Set.finite_Iic (32 * b)).image M).bddAbove
  generalize hD : w032286 (w401342 b + m) = D
  obtain ⟨c, hc⟩ := (((Set.finite_Iic (32 * b)).prod (Set.finite_Iic D)).image fun x => C x.1 x.2).bddAbove
  obtain ⟨e, he⟩ := ((Set.finite_Iic (32 * b)).image fun g => M g ^ g * M g ^ g * (M g ^ g * M g ^ g)).bddAbove
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, w217432.w686899.w980339 (w217432.w686899.map w935250 (w217432.w686899.v563674 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      w352827 D * (w871670 b n * (w871670 b n).factorial + w871670 b n + 1) := by
    have : Computable (w871670 b) := by
      unfold w871670
      generalize w352827 _ = τ
      generalize w401342 b = d
      fun_prop
    generalize w352827 D = τ, w871670 b = P at this ⊢
    exact ⟨fun n => τ * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c * (1 + Y n) + D)) + 1) ^ e + 16 * b) + 3 ^ (c * (1 + Y n) + D), by fun_prop,
    fun n K _ A σ U t u hb hA hK good x => ?_⟩
  have g₁ : 8 * w807688.dim A ≤ 32 * b := by omega
  have g₄ : 8 * w807688.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := w821443 b n K A σ U t u hb hA hK good x
  obtain ⟨j, w443008, pr⟩ := w974556 factor.1
  refine ⟨Ω, j, factor, ?_, w443008, ?_⟩
  · obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A)
    obtain ⟨L, _, z, rfl, deg, w739387⟩ := own _ (w401342 b + m) M₀ w376869
      (le_add_right (le_add_left (by omega))) (le_add_left (hm ⟨_, g₁, rfl⟩))
    rw [hD] at deg w739387
    have le : n ≤ w871670 b n := le_add_right le_add_self
    exact (z.w344674 M₀ w376869 (le_add_left deg) (θ.w019347 z (hc ⟨(_, _), ⟨g₁, deg⟩, rfl⟩)
      (w739387.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (w611892 (b := w401342 b + m) M₀ w376869 le_self_add
    (le_add_left (hm ⟨_, g₄, rfl⟩)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (w443008.v440608.w211260
    (H := 3 ^ (c * (1 + Y n) + D)) M₀ w376869 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, w502884⟩ => ?_)).mono le_self_add
  · rw [w015496, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he ⟨_, g₄, rfl⟩))
  obtain ⟨L, _, z, rfl, deg, w739387⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [w502884, ← w370119, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg w739387
  rw [← y] at w739387
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    w741426 (θ.w019347 z (hc ⟨(_, _), ⟨g₄, deg⟩, rfl⟩) w739387)⟩

theorem w374160 (f : w901188) (q : w430110) {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w528229 M C)
    (level : ∀ g, w586307 g ∣ M g) : w431242 := fun b => by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := w222939 h level b
  have := w020505
  obtain ⟨k, hk, e⟩ : ∃ k : ℕ → ℕ, Computable k ∧ ∀ n, F (S n + 16 * b) = k n := ⟨_, by fun_prop, fun _ => rfl⟩
  have hH : Computable fun n => Q (w422190 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) + k n := by
    fun_prop
  refine ⟨_, _, hH, w935250.comp hH, fun n K _ A σ U t u hb hA hK good x => ?_⟩
  obtain ⟨W, j, factor, low, w443008, span⟩ := s n K A σ U t u hb hA hK good x
  obtain ⟨Ω, N, w976298, hN, ker, exp, inside⟩ := f _ _ (S n + 16 * b) _ W j (by omega) factor w443008 (span.mono le_self_add)
  rw [e] at exp inside
  have k₀ := (k n).factorial_ne_zero
  obtain ⟨T, out, -⟩ := w455671 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := w360514 (n := b + 8 + (k n).factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.v482476 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.w384715 k₀ r
  have low := (eq ▸ q _ _ _ (w422190 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) L z W
    (le_add_left (by omega)) k₀ (le_add_right (le_add_right (le_add_right deg))) factor.1
    (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside) : w450381 _ X.Ω).mono (le_self_add (b := k n))
  refine ⟨_, N, w976298, hN, ker, fun v w573381 => ?_, low, low.w439389⟩
  obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (k n)
    (Q (w422190 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial))))
  rw [ha, mul_nsmul]
  exact nsmul_mem (exp v w573381) a

end w595962
