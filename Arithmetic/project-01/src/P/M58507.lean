import P.M57589
import P.M22079
import P.M83463
import P.M16361
import P.M91928

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M L : w870640} [NumberField K] [NumberField M] [NumberField L] {A : w589644 K} {e : w340002 →+* ℂ}
  {ε : ℚ → w340002} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)}

theorem w265173.v452872 (z : w265173 X π W φ l) (le : K ≤ L) (f : ∀ γ : v419327 L, w925012 ε π φ (w217432.v163401 le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ (∀ γ (a a' : w811617 n),
      (∀ i, w217432.v163401 le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, w733712 (fun (γ : v419327 K) (P : v790910.w207321 A) => γ • P) m → w733712 (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, w457948, law⟩ := z.v008408
  let w : v419327 L →* AddMonoid.End (v790910.w207321 A) :=
    (DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 A)).comp (w217432.v163401 le)
  let ρ : ι → w811617 n →+ v790910.w207321 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w663529.w876982 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N w314287
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ w123946.w829584 n := z.low
  have up : ∀ a ∈ w123946.w829584 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := w480444 w ρ (w123946.w829584 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, w269440⟩ := w239205.T.w459602.v804236 (r := 2) l z.iso.ne
  have fx : ∀ γ : v419327 L, (∀ (j : ℕ) (P : v790910.w207321 A), 2 ^ j • P = 0 → w217432.v163401 le γ • P = P) →
      ∀ j, w073952 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w233640 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := w269440
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have w691979 : w294945 ε θ Φ := by
    refine w667691 w457948 ⟨fun γ N w314287 => ?_, fun N w314287 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N w314287
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : w529675 n N × ι => w357067.w409063.w371546 (ρ x.2 (w837989 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := w123946.w938414.w831976 w314287 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (w217432.v163401 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.w774495.w420516.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, w691979, w457948⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : w811617 n ⧸ w123946.w829584 n) = x • (p ^ s • a : w811617 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (w217432.v163401 le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end w357067.w664428

end
