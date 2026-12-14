import P.M26497
import P.M52667
import P.M06210

set_option autoImplicit false
noncomputable section
namespace w399838.F.w074002
open w581521 w581521.w063846
variable {a b k t x κ : ℕ}

theorem w765902 (k x : ℕ) : x ≤ w731930 k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem w466836 (j k x : ℕ) : w731930 (j + k) x = w731930 k (w731930 j x) := k.rec rfl fun _ h => congrArg (2 ^ ·) h
theorem w604282 (k : ℕ) (l : a ≤ b) : w731930 k a ≤ w731930 k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem w301140 (l : k ≤ t) (h : a ≤ b) : w731930 k a ≤ w731930 t b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (w604282 k h).trans ((w765902 j _).trans_eq (w466836 ..).symm)
theorem w596892 (h : 4 ≤ t) (l : k ≤ t) : t ^ k ≤ w731930 2 t := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans ((pow_mul ..).ge.trans
    (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ l).trans ?_)))
  clear l
  change _ ≤ 2 ^ t
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t u v => rw [pow_succ]; nlinarith
theorem v952775 (n δ e : ℕ) (h : 16 ≤ b) (l : 8 * b ≤ κ) (l' : a < κ) :
    (a + 1) * (w731930 3 b * (v778588 n b (a * δ + 1) (16 * b * e) + 1)) ^ 8 ≤ w131897 n κ δ e := by
  unfold v778588 w131897
  have u : a * δ + 1 + 16 * b * e + b ≤ (δ + e + κ) ^ 3 := by
    have := Nat.mul_le_mul_right δ l'.le
    have := Nat.mul_le_mul_right e l
    have : 2 * (δ + e + κ) ^ 2 ≤ (δ + e + κ) ^ 3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have k : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have v := (w301140 (le_refl (n ^ 2 + 60)) (u.trans (w596892 (by omega) (by omega)))).trans_eq (w466836 ..).symm
  have w : w731930 3 b ≤ w731930 (2 + (n ^ 2 + 60)) x := w301140 (by omega) (by omega)
  have z := w765902 (2 + (n ^ 2 + 60)) x
  refine le_trans ?_ (((w596892 (k := 25) (by omega) (by omega)).trans_eq (w466836 (2 + (n ^ 2 + 60)) 2 x).symm).trans (w301140 (by omega) le_rfl))
  generalize w731930 (2 + (n ^ 2 + 60)) x = y at *
  exact (Nat.mul_le_mul (by omega : _ ≤ y) (Nat.pow_le_pow_left (Nat.mul_le_mul w ((Nat.succ_le_succ v).trans
    (by nlinarith : y + 1 ≤ y * y))) 8)).trans_eq (by ring)
variable {n r M : ℕ} {L : w148367 n} {J : Fin n → ℝ} {θ : Fin r → w196953 L J → ℂ} {ζ : ℂ}
theorem w267204 (h : v827334 L J θ M a ζ) (l : a ≤ b) : v827334 L J θ M b ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, w117227 a P → w117227 b P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem w909447 {C} (h : v475981 L J θ M ζ C a) (p : 0 < a) (l : a ≤ b) : v475981 L J θ M ζ C b := fun Γ u v V w =>
  ⟨(h Γ u v V w).1, fun δ d e K e0 k z c => let ⟨a1, a2, a3⟩ := (h Γ u v V w).2 δ d e K e0 k z c
    ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
      rw [← Nat.cast_mul]
      rcases (C δ 1 * d).eq_zero_or_pos with y | y
      · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
      · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩⟩
theorem fin (sp : w007567) (fr : w662694) {S : w911996} {D : w063846} {θ : Fin r → w196953 D.L D.y₀ → ℂ} (M0 : 0 < M) (w654583 : 3 ∣ M)
    (z : (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ}) (w097175 : v827334 D.L D.y₀ θ M t ζ) (w : w534253 D ((S.C D).θ M) θ ζ a)
    (d : w704127 D M ((S.C D).θ M) b (v778588 D.n b)) (c : w260641 D M ((S.C D).θ M) b) (h : 16 ≤ b) (q : (S.C D).r M ≤ b) (l : 8 * b ≤ κ)
    (l' : a < κ) : v475981 D.L D.y₀ θ M ζ (w131897 D.n κ) κ := by
  refine w909447 (w616672 w (fr D M _ _ _ M0 w654583 ((S.C D).base M M0 w654583).1 ζ b _ ?_ (sp S D M M0 w654583 ζ z) d c h
    ((Fintype.card_fin _).trans_le q)) fun δ e => v952775 _ δ e h l l') (by omega) l
  obtain ⟨P, p0, -, p⟩ := w097175.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

theorem w545422 : w705089 := fun sp fr w040329 w457948 ⟨S, h⟩ w080424 n L J M _ m _ M0 w654583 _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 w654583
  have s₀ := sp S D M M0 w654583 _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', w097175, t⟩ := w457948 D M _ _ _ M0 w654583 B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨b₀, c⟩ := w040329 S h D M M0 w654583
  obtain ⟨b₁, d⟩ := w080424 D (S.C D) M M0 w654583
  obtain ⟨b, hb⟩ : ∃ b, 16 + b₀ + b₁ + R + a + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  exact ⟨8 * b, r, θ, ζ, w267204 w097175 (by omega), fin sp fr M0 w654583 z' w097175 t (d b (by omega)) (c b (by omega)) (by omega) (by omega)
    le_rfl (by omega)⟩

theorem w374330 {F : ℕ → ℕ} (g : w265480 F) (h : ∀ R, w524132 R → F R ≤ ack 18 R) (s : ℕ) : 8 * F (F (s + 65536)) ≤ w927159 s := by
  have b : w524132 (s + 65536) := le_add_self
  have w747348 : w524132 (F (s + 65536)) := b.trans (w399838.J.v124077 g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := w399838.J.w531275 (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (w693945.v665522 (j := 0) (w747348.trans (w399838.J.v124077 g _)) (le_trans (by decide) (w747348.trans (w399838.J.v124077 g _))) le_rfl).trans
    ((ack_mono_left _ (show 6 ≤ 18 by decide)).trans ((k ((h _ w747348).trans (k ((h _ b).trans (k u))))).trans (w399838.J.v104270 20 (by omega))))
theorem w812365 : w408297 := fun sp fr mv F ok w222759 => by
  suffices h : v783589 fun {n} L J M s => ∃ (r : ℕ) (θ : Fin r → w196953 L J → ℂ), ∃ ζ, v827334 L J θ M (w927159 s) ζ ∧
      v475981 L J θ M ζ (w131897 n (w927159 (w927159 s))) (w927159 (w927159 s)) from
    ⟨h, fun n L J M s a b c d e => let ⟨r, θ, ζ, u, _⟩ := h n L J M s a b c d e; ⟨r, θ, ζ, u⟩⟩
  intro n L J M s m w942729 M0 w654583 l
  have g := ok.w779923.1.tow265480
  have b : w524132 (s + 65536) := le_add_self
  have r := w399838.J.v124077 g
  have w710186 : ∀ {x}, s ≤ x → v721114 L x := fun o => ⟨w942729.1.trans o, fun a j k => (w942729.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', w630743, w367541⟩ := ok.w253539 n L _ b (w710186 le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ w630743⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : w224615 D (F (s + 65536)) := ⟨b.trans (r _), w710186 (le_self_add.trans (r _)), w367541⟩
  have l : v080436 M (F (s + 65536)) := ⟨M0, w654583, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, w597550⟩ := w801752 ok.w457948
  obtain ⟨a, a1, q, θ, ζ, z, w097175, t⟩ := w222759 D _ M _ sd (w597550 D) l
  have k := w374330 g ok.w779923.2 s
  have k' := w001584 (w927159 s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := (mv _ _ J m _ w630743).2 M (w927159 s) q θ ζ _ _ (w267204 w097175 (by omega)) (fin sp fr M0 w654583 z w097175 t (ok.w996675 D _ M _ sd (w597550 D) l)
    (ok.w040329 D _ M _ sd (w597550 D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.w779923.1.w085608 _)) (k.trans k') (by omega))
  exact ⟨q, θ', ζ, u⟩

end w399838.F.w074002
