import P.M73109
import P.M86607
import P.M77851
import P.M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix Finset w581521.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : w148367 n} {h : w295602 n ℚ_[q]} {E : ℤ → w427199 n ℚ_[q]} {τ τ' κ κ' : w427199 n ℚ_[q]}
variable (H : w351293 L c h E)
include H
end
variable {D : w063846} {C : D.v410370} {p N N' : ℕ} {a b g : w427199 D.n (w119390 p)} {𝔱 : w508236 D.n} {π : w427199 D.n ℚ}
theorem w204657 (s c₁ c₂ : ℕ) : w399838.Y.w213904 ((w399838.Y.w943200 s).v873474 ((w399838.Y.w943200 c₁).v873474 (w399838.Y.w943200 c₂))) (w399838.Y.v836415 1) w399838.Y.w943200 fun (K : ℕ) => ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.w951349 s).w173738 (Le.c a.1 1)).v558972 ((((((Le.c a.1 3).v558972 N).v558972 p).w951349 c₁).w173738
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
omit [Fact p.Prime] in
theorem w201020 (grp : w843167) (w857745 : w156485) (w546767 : w419137) (rat : w982080) (wr : w074782) (w109143 : w851932.w851079) (f1 : w230523.w459039) (w444202 : w810138.w527224.w248785)
    (w566004 : w399838.w814828.v541060) (ch : w280036 → E.w253004) : w471068 := fun w733844 D C g w996693 => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g w996693
  obtain ⟨c1, -, w857745⟩ := w857745 D C g w996693
  obtain ⟨c2, -, w546767⟩ := w546767 D C g w996693
  obtain ⟨w915672, -, rat⟩ := rat D C g w996693
  obtain ⟨c, c', w048308⟩ := w048308 wr w109143 f1 w444202 w566004 (ch w733844) D
  obtain ⟨K₀, hK⟩ := w204657 (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + w915672 + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy w235882
    ⟨w488808, ⟨x, mt⟩, tg⟩ i f w314287 w583643 w807418 => ?_⟩
  obtain ⟨w979360, G2, w792351, -, w557516⟩ := grp p e he (by omega)
  obtain ⟨w001209, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace w857745 := (w857745 p e he (by omega)).2
  replace w546767 := w546767 p e he (by omega) 3 N γ (w342685 p θ)
  subst he
  have h3 : 3 < p := by omega
  have w086941 := w283741 w792351
  have I := (w979360 e.w611110 (.inl (.inr rfl))).2
  obtain ⟨π, pj, w048308⟩ := w048308 𝔱 x δ N₀ j mt i f w314287 w583643 w807418
  have a0 := log_natCast_nonneg N₀
  have w617143 : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have w020316 : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have w209388 : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have w574720 := K₀.cast_nonneg (α := ℝ)
  generalize w512847 : N * p + log N₀ = Z
  have w749787 : 2 ≤ Z := by linarith
  have w590009 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := v896483 (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 w590009 w048308 (hK Z _ _ N p ⟨w749787, a0, by linarith⟩
    ⟨w749787, log_nonneg w590009, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨w749787, by linarith, by linarith⟩ ⟨w749787, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, w786328, hQ⟩ : ∃ Q : _ × _ → w661628 p, Function.Injective Q ∧ ∀ t, w565168 D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta w807418 lc using fun t => v918804 h3 G2 (fun g u => (w857745 g u).1) c0 (Q t) (w557516 _) w488808 pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, w798844, -⟩ := id bs
  have w592729 : v035323 P (P.v475459 (w342685 p θ)) := w583579 w957932.v419109 (w957932.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.w932978) (w669257.v419109 ok.1)
  have w391106 : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.w994853 h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ w655860 w305028 w449444 w550086 w173977 using fun k => w546767 _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.w915672 h3⟩
    (by simp) (K.w803180 hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨w001209, w592729, G2 (m _), by rw [w391106 _ _ u.1]; exact w760441 h3 w798844, by rw [w391106 _ _ u.2]; exact w852816 hθ⟩
  choose w403562 st using fun k => r2 _ (w305028 k) (w178935 h3 (w173977 k))
  have w := fun k => (r1 _ _ (st k)).2 (w449444 k)
  have w724743 : ∀ g ∈ w476069.G e.H ⊤ e.W.toSubring, e.I g := fun g h => w476069.w740360 (e.v224196 (by omega)) h
  obtain ⟨F, hF⟩ := e.v500975 e.s.N
  obtain ⟨k₁, k₂, w183657, w568829⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (w403562 k)) (by simp)
  have w958949 := fun k => w017802 (w017802 (w807418 (k, i₁ k)) (w760441 h3 (w655860 k))) (w036898 (w807418 (k, i₂ k)))
  have w972854 : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (w786328.ne (a₁ := (k₂, i₂ k₂)) fun u => w183657 (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.w282462 h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (w786328.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.w951349 ⟨w749787, Nat.cast_nonneg _, (hQ t).2⟩ _
  have w396367 := w017802 (w036898 (w958949 k₂)) (w958949 k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → w427199 D.n (w119390 p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at w305028 w449444 w550086 w173977 st w972854 w396367
  have w281353 := K.w994853 h3 (G2 (w305028 k₂))
  have ir := K.w282462 h3 (G2 (w305028 k₂))
  have g1 := (I _ (w305028 k₂)).2.1
  have g2 := (I _ g1).2.2 _ (w305028 k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← w281353, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have w588463 := w208219 h3 w086941 (w173977 k₂) (G2 g2)
  rw [w734951, ← mul_assoc, ir, one_mul] at w588463
  obtain ⟨j', s'⟩ := r2 _ g2 (w436521 h3 (w178935 h3 (w173977 k₁)) w588463)
  have e1 : w403562 k₂ * j' = w403562 k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := w790433 e.hH.1 (w k₂).1
  have w942729 := Loc.S.mul (w724743 _ gi.1) (hF _ _ (w724743 _ (w k₁).1) (w724743 _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 w568829)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at w942729
  have t' := (tg _ g2).1.1 ⟨cm _ w449444, cm _ w550086⟩
  refine ⟨_, j', _, _, ⟨s', cm _ w449444, fun i => ?_⟩, t', w396367, ?_, lc _ _ _ (K.w459576 (K.w520097 h3 (w655860 k₂)) (w655860 k₁)) w972854 t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (w942729.i.pow _) w942729 i
  · rw [mul_one, mul_one]
    exact (((L _).v558972 (L _)).v558972 ((L _).v558972 (L _))).up (by omega)
end w581521.w380013.A
