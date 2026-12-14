import P.M83250
import P.M63322
import P.M59095
import P.M81506
import P.M30299
import P.M39338
import P.M52004
set_option autoImplicit false

noncomputable section
namespace w249175.P.w885523
open w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428

theorem v062926 {K M : w870640} {A : w589644 K} {e : Q →+* ℂ} {ε : ℚ → Q} {g : ℕ} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} (h : w269095 A X π)
    (σ : v419327 K) (f : ∀ P : v790910.w207321 A, 4 • P = 0 → σ • P = P) (u : w357067.w664428.w707904 X.Ω) (hu : ∀ a, π a = 0 → π (u.1 a) = 0) {a a' : w811617 (Fin g)}
    (r : σ • π a = π a') : σ • π (u.1 a) = π (u.1 a') := by
  obtain ⟨α, fin, act⟩ := h.v089970
  let O : AddSubgroup (w357067.w664428.w707904 X.Ω) :=
    { carrier := {u | ∀ a, π a = 0 → π (u.1 a) = 0}
      add_mem' := fun {x y} p q a z => by
        show π (x.1 a + y.1 a) = 0
        rw [map_add, p a z, q a z, add_zero]
      zero_mem' := fun _ _ => map_zero π
      neg_mem' := fun {x} p a z => by
        show π (-(x.1 a)) = 0
        rw [map_neg, p a z, neg_zero] }
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨α σ, σ, rfl⟩ : α.range))
  have hn' : α σ ^ n = 1 := congrArg Subtype.val hn
  have key : α σ u = u := by
    refine w410811 (O := O) (fun x p => ?_) (fun x p => ?_) n n0.ne' (AddMonoidHom.mk' (α σ) (map_add _)) (fun x p => ?_) (fun x => ?_) u hu
    · have : (2 : ℚ) • x = 0 := by
        rw [← p, two_smul, two_nsmul]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · have k : ∀ b, π b = 0 → x.1 b = 0 := fun b z => by
        have q : ∀ k : ℕ, ∃ l : (Fin g → ℤ) × (Fin g → ℤ), x.1 b = 2 ^ k • ((fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) : w811617 (Fin g)) := fun k => by
          obtain ⟨y, m, rfl⟩ := p k
          obtain ⟨l, e⟩ := w123946.w663529.w230604.1 (h.ker.1 (m b z))
          exact ⟨l, by rw [← e]; rfl⟩
        exact Prod.ext (funext fun i => w117377 fun k => (q k).elim fun l e => ⟨l.1 i, congrArg (·.1 i) e⟩)
          (funext fun i => w117377 fun k => (q k).elim fun l e => ⟨l.2 i, congrArg (·.2 i) e⟩)
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      obtain ⟨m, m0, z⟩ := w585191 h b
      have := k (m • b) ((map_nsmul _ _ _).trans z)
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 m0)
    · refine ⟨(4 : ℚ)⁻¹ • (α σ x - x), fun b z => ?_, ?_⟩
      · have w033666 : 4 • (4 : ℚ)⁻¹ • b = b := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          norm_num
        have q := act σ x p _ _ (f (π ((4 : ℚ)⁻¹ • b)) (by rw [← map_nsmul, w033666, z]))
        rw [f _ (by rw [← map_nsmul, ← map_nsmul, w033666, p b z])] at q
        show π ((4 : ℚ)⁻¹ • ((α σ x).1 b - x.1 b)) = 0
        rw [smul_sub, ← map_smul, ← map_smul, map_sub, ← q, sub_self]
      · show α σ x = _
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        norm_num
    · show (α σ)^[n] x = x
      rw [← AlgEquiv.coe_pow, hn']
      rfl
  have := act σ u hu a a' r
  rwa [key] at this

theorem w443008 (w715738 : w188430) (w026343 : w284246) {h : ℕ} {e : Q →+* ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {c : ℂ} {ε : ℚ → Q} {θ : w811617 (Fin h) → Q} (w457948 : w558391 e W c ε θ)
    {a b : w811617 (Fin h)} (l : a - b ∈ w829584 _) : w478944 (w972854 4 ε θ a) (w972854 4 ε θ b) := by
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := w715738 h e W c ε θ w457948
  obtain ⟨-, q, -⟩ := w026343 h e W c ε θ w457948 T x τ ρ p
  have t : τ a = τ b := sub_eq_zero.1 ((map_sub τ a b).symm.trans (p.inj (((p.tor _).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (w959501.2 l))).trans (map_zero ρ).symm)))
  obtain ⟨s, s0, u⟩ := q a
  obtain ⟨s', s1, v⟩ := q b
  refine ⟨s / s', div_ne_zero s0 s1, ?_⟩
  rw [u, v, t, smul_smul, div_mul_cancel₀ _ s1]

end w249175.P.w885523

open w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 w249175.P.w885523 in
theorem w249175.P.w609940 (w715738 : w249175.w188430) (w026343 : w249175.w284246) (w296462 : w249175.w828721) : w249175.w854589 := by
  intro K _ A m c s ψ hψ γ a a' r
  have w702372 : (s.l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.un.iso.ne
  obtain ⟨b, rfl⟩ : ∃ b, a = s.l • b := ⟨(s.l : ℚ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ w702372]⟩
  obtain ⟨b', r'⟩ := s.un.w774495.w397491 (w249175.w670872 s.le γ) b
  have w456038 : ψ (a' - s.l • b') ∈ w829584 _ := hψ.2 _ (by rw [map_sub, map_nsmul, ← r, ← r', map_nsmul, smul_comm, sub_self])
  obtain ⟨N, w314287, z⟩ := w585191 s.un.w774495 (s.l • b)
  have w475049 : N • ψ (s.l • b) ∈ w829584 _ := map_nsmul ψ N _ ▸ hψ.2 _ ((map_nsmul _ _ _).trans z)
  obtain ⟨U, u1, w780697, w991243⟩ := s.law γ N w314287
  rw [(w296462 _ _ _ _ _ _ s.w457948 s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ N U _ w314287 u1 w780697 w475049]
  refine w443008 w715738 w026343 s.w457948 ?_
  have w303567 : ψ (s.l • b') - U (ψ (s.l • b)) ∈ w829584 _ := s.un.low _ fun i => by
    have q := v062926 s.un.w774495 (w249175.w670872 s.le γ) (fun P p => s.fix γ P (by rw [show 8 = 4 * 2 from rfl, mul_nsmul, p, smul_zero]))
      ⟨s.l • (s.φ i ∘ₗ ψ), nsmul_mem ((w490224 s.X.w457948.sg).2 (w387953 hψ.1 (s.un.iso.lin i))) _⟩ (fun x p => s.un.up _ (hψ.2 x p) i) r'
    rw [map_sub, map_sub, ← w991243 _ w475049 i, map_nsmul ψ, map_nsmul ψ, map_nsmul (s.φ i), map_nsmul (s.φ i)]
    exact sub_eq_zero.2 q.symm
  have := add_mem w456038 w303567
  rwa [map_sub, sub_add_sub_cancel] at this
