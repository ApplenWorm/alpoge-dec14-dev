import P.M83250
import P.M17987
import P.M81176
import P.M68068
import P.M23316
import P.M96191
import P.M94952
import P.M52004
set_option autoImplicit false

noncomputable section
namespace w249175.P.w559070
open w217432 v790910 w242173.K w123946 w892023 w357067 w357067.w664428 Module
variable {K M : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g l h : ℕ}

theorem w397363 [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : v790910.dim A = g) : ∃ (k : w870640) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * 16) ∧ ∀ γ : v419327 k, w357067.w664428.w409063 A ε (w217432.v163401 le γ) := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, w273849, -⟩ := w814108.w512005 (K := K) (by norm_num) one
  have w376869 : 8 ≠ 0 := by norm_num
  have fin := w209888.w115726 w123946.v490912 A w376869
  obtain ⟨K₂, i, le₂, w468718, w660804⟩ := w814108.w235671
    ((DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 A)).comp (w217432.v163401 le₁)) fin (d ▸ (w123946.v490912 _ A _ w376869).2.le)
    ((w209888.w962414 fin).imp fun S k γ => k (w217432.v163401 le₁ γ))
  exact ⟨K₂, i, le₁.trans le₂, w468718.trans (Nat.mul_le_mul_left _ w273849), fun γ =>
    ⟨(w660804 (w217432.v163401 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩⟩

theorem w499190 {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → w811617 (Fin h) →ₗ[ℚ] w811617 (Fin g)} (z : w265173 X π W φ l) {k : w870640} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : v419327 k) a, ∃ a', (∀ i, w217432.v163401 le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ w123946.w829584 _ → a' ∈ w123946.w829584 _)) :
    ∃ (k' : w870640) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (32 ^ (2 * h)).factorial * finrank ℚ k ∧
      ∀ (γ : v419327 k') a a', 32 • a ∈ w123946.w829584 _ → (∀ i, w217432.v163401 (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ w123946.w829584 _ := by
  obtain ⟨w, hw⟩ := w056137.v089970 ((DistribMulAction.toAddMonoidEnd (v419327 K) (Fin 8 → v790910.w207321 A)).comp (w217432.v163401 le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (w123946.w829584 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have h32 : 32 ≠ 0 := by norm_num
  have fin := w209888.w115726 w123946.v490912 A (mul_ne_zero z.iso.ne h32)
  obtain ⟨S, hS⟩ := w209888.w962414 (X := A) (s := {P | (l * 32) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := w814108.w235671 w (w634685 h32).1 (w634685 h32).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have m : 32 • a ∈ w123946.w829584 _ := (QuotientAddGroup.eq_zero_iff _).1 o
    refine hw γ a a (funext fun i => hS (w217432.v163401 le γ) f (π (φ i a)) ?_)
    have := z.up _ m i
    rw [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
    exact this⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_⟩
  exact (hw (w217432.v163401 le' γ) a a' (funext q)).symm.trans
    ((fx (w217432.v163401 le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (32 • a)).2 m))
end w249175.P.w559070

open w217432 Module in
theorem w249175.P.w362200 (t : w249175.w573538) (w090126 : w249175.w255795) (w774495 : w249175.w370870) (sh : w439130.w611278.Dual.w159686) : w249175.w355281 := by
  intro K _ A m c
  have e : w249175.Q →+* ℂ := (IsAlgClosed.lift : w249175.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := w090126 K A m c e
  obtain ⟨M, i, X, π, rfl, b, w464246⟩ := w774495 K (w249175.w691979 A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, w384715, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, w457948, lw⟩ := z.v008408
  obtain ⟨k, _, le, deg, fx⟩ := w559070.w397363 hε em.tr.dim
  obtain ⟨k', _, le', w985445, fx'⟩ := w559070.w499190 z le fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w123946.w663529.w876982 a
    obtain ⟨U, ac, hU⟩ := lw _ (w384715 _ (fx γ)) N w314287
    exact ⟨U a, hU a hN, ac.1 a⟩
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, w086941 := i, emb := em, w464246 := w464246, un := z, w381272 := s, w457948 := w457948, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (w249175.w670872 le' σ)).1 P o, law := fun σ N w314287 => ?_ }⟩
  · have q := (w056137.size A.dim _ (t.2.1 0 A.dim)).trans (t.2.2.1 0 A.dim _ le_rfl)
    refine w985445.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ 16, ← mul_assoc _ 16, ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (w384715 _ (fx (w249175.w670872 le' σ))) (32 * N) (mul_ne_zero (by norm_num) w314287)
    refine ⟨U, ac, fun a o => fx' (w249175.w670872 le_rfl σ) a _ o (hU a ?_), fun a o => hU a ?_⟩
    · rw [mul_comm 32 N, mul_smul]
      exact nsmul_mem o N
    · rw [mul_smul]
      exact nsmul_mem o 32
