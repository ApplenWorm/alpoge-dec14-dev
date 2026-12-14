import P.M02511
import P.M27224
import P.M48846
import P.M27885
import P.M01129
import P.M01202

namespace w595962

open w814108 w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 NumberField

theorem w062819 {K M : w870640} [NumberField K] [NumberField M] {A : w589644 K} {e ε g l h}
    {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : w265173 X π W φ l) : ∃ ψ : Fin 4 × Fin 8 → _, w265173 X π (w102873 W) ψ l ∧ ∀ γ, w925012 ε π φ γ → w925012 ε π ψ γ := by
  let q := w393395 h
  have rr : ∀ a, w039537 q.symm (w039537 q a) = a := w536091 q.symm
  have l₁ : w270328 (w102873 W) (blockDiagonal' fun _ : Fin 4 => W) (w039537 q.symm) := by
    simpa [w102873, q] using w889145 q.symm (w102873 W)
  have mem : ∀ a ∈ w123946.w829584 _, ∀ k, w314679 k (w039537 q.symm a) ∈ w123946.w829584 _ := fun a o => w285992.1 (w343051 q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ w314679 x.1 ∘ₗ w039537 q.symm, ⟨z.w774495, w412487 q (w661076 fun _ => z.sg), ⟨fun x => w387953
    (w387953 l₁ (w931678 x.1)) (z.iso.lin x.2), fun a b => ?_, z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ => ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← w037596 q.symm a b, w203326]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.w069986 fun i => x (k, i)
    exact ⟨w039537 q (v569708 a), fun y => (congrArg (fun b => φ y.2 (w314679 y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [w536091] using w343051 q (w285992.2 fun k => z.low (w314679 k (w039537 q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, w188269⟩ := k N U d u
  refine ⟨w039537 q ∘ₗ w259928 (fun _ => U') ∘ₗ w039537 q.symm, fun x a => ?_, fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, w592463, u₁]
  · have := w343051 q ((w285992 (a := w259928 (fun _ => U') (w039537 q.symm a) - w039537 q.symm a)).2 fun k => by
      rw [map_sub, w592463]
      exact w188269 _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, w536091] at this

theorem w146794 {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧ a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) : b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

theorem w539331 {K L : w870640} [NumberField K] [NumberField L] {e ε g n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : v419327 L, w073952 Y.Φ (w217432.v163401 le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ n)
    (w420516 : ∀ (w : w793557 L) (E : v200799 w) (γ : v419327 L), n < E.p → w963085 E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      w073952 Y.Φ (w217432.v163401 le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : w668437 n P) :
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
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hL hg (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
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

def w401342 (n : ℕ) : ℕ := (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

theorem w894594 : w520561 := by
  have hc : Computable w401342 := by
    unfold w401342
    fun_prop
  have ht := w571240
  refine ⟨fun n => w401342 n + 3 ^ (w352827 (w401342 n) * (n * n.factorial + n + 1)), by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  beta_reduce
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
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun P hP => ?_⟩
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
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * n) by omega))) (Y.w691979.cont _ h32)
  have deg : finrank ℚ L ≤ w401342 n := (w982306.trans (Nat.mul_le_mul_left _ (w468718.trans
    (Nat.mul_le_mul_left _ (w273849.trans (Nat.mul_le_mul_right _ hK.1)))))).trans le_self_add
  have w641148 : 32 * n + 2 ≤ w401342 n := le_add_self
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
  exact w976298 ▸ w539331 Y w514597 (fun γ => (w262473 (w217432.v163401 w514597 γ)).1 γ.2) ⟨deg.trans le_self_add,
    le_add_left (w146794 hK s₂ w739387)⟩ (le_add_right (le_trans (by omega) w641148)) (fun w E γ lt h =>
      hY (w217432.v163401 w514597 γ) _ E.prime.out (w560527 (w := w711555.v113605 (E.e.comp (algebraMap K w340002))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right (le_trans (by omega) w641148)) lt) h)) hP

end w595962
