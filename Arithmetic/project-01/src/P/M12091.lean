import P.M43912
import P.M63017
import P.M57287
set_option autoImplicit false

namespace w624930.v035323
open w740347.v035323
open MvPolynomial Filter w955610 E291425

theorem w996675 (σ : w816080) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, w114112 (M := M) v818239 δ e (n i)) :
    Nonempty (w704127 σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, w560602, w531508, w142267, a7, w955566, w595379, b, c⟩ := w486563 (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.w940832, fun _ _ => Germ.coe_eq⟩ two n hn w663510 A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, w560602, w531508, w142267, fun x h => a7 x fun P p => h p⟩, κ, w955566, w595379, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem v040221 : w883958 := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : w985791.w201436 K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) |
        w943200 Height.logHeight (v644959 f.F) δ (1 * (n + 1)) x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    refine ⟨(Finset.range (d + 1)).sup B + 1 + 1, fun K _ _ f l => ?_⟩
    have q : B (Module.finrank ℚ K) ≤ _ := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))
    generalize (Finset.range (d + 1)).sup B = b at q
    refine (Set.encard_le_encard fun x hx => ?_).trans ((hB _ K _ inferInstance f rfl).trans (Nat.cast_le.2 (by omega)))
    replace hx : ((b + 1 + 1 : ℕ) : ℝ) * f.v599583 x.rep ≤ 1 := hx
    obtain ⟨C, hC⟩ := v745273 two f x.rep
    refine w943200.mono Height.logHeight_nonneg (l := b + 1) (by omega) ⟨((b + 1 : ℕ) + 1) * C, fun n =>
      (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
    rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
    exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl
  obtain ⟨M, hM⟩ := w562050 (k := w687479) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    w996675 _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      refine hM δ n K f.F f.hom f.w458269 a _ _ Height.logHeight_nonneg (fun e L hL => ?_) b
      choose P w047994 w260135 using hL
      refine (v156560 P w047994).imp fun C hC x => ?_
      rw [show L (w740347.v035323.w401430 fun s j => e s (x j)) = _ from funext fun t => (w260135 t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((w639209 _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => w185588 (e s) x, Finset.sum_const, Finset.card_fin, ← a, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])⟩

end w624930.v035323
