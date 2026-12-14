import P.M89191
import P.M67857
import P.M04983

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.w909238.w927134
open w581521 w399838.K w399838.U.w313887 w399838.F.w074002

theorem w006725 {b₀ b k κ : ℕ} (n δ e : ℕ) (h : 16 ≤ b) (l₀ : b₀ ≤ b) (l₁ : k ≤ b) (l : 16 * b * b ≤ κ) :
    w731930 3 b * ((w731930 3 b₀ * (v778588 n b₀ (k * δ + 1) (16 * b₀ * (b * e)) + 1)) ^ 8 +
      (w731930 3 b₀ * (v778588 n b₀ (k * δ + 1) (16 * b₀ * 1) + 1)) ^ 8 + 1) ^ b ≤ w131897 n κ δ e := by
  unfold v778588 w131897
  have q : 256 * b ≤ κ := le_trans (by nlinarith) l
  have w087246 : k * δ ≤ κ * δ := Nat.mul_le_mul_right δ (by omega)
  have w105579 : 16 * b₀ * (b * e) ≤ κ * e := (mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right e ((Nat.mul_le_mul_right b (Nat.mul_le_mul_left 16 l₀)).trans l))
  have w358612 : κ ≤ κ * κ := Nat.le_mul_self κ
  have w862949 : κ * δ + κ * e + κ * κ ≤ (δ + e + κ) ^ 2 := by nlinarith [Nat.zero_le (δ * δ), Nat.zero_le (δ * e), Nat.zero_le (e * e)]
  have u : k * δ + 1 + 16 * b₀ * (b * e) + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have u' : k * δ + 1 + 16 * b₀ * 1 + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have w349351 : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have z := F.w074002.w765902 (2 + (n ^ 2 + 60)) x
  have w : w731930 3 b ≤ w731930 (2 + (n ^ 2 + 60)) x := F.w074002.w301140 (by omega) (by omega)
  have v : ∀ {t}, t ≤ x ^ 2 → (w731930 3 b₀ * (w731930 (n ^ 2 + 60) t + 1)) ^ 8 ≤ w731930 (2 + (n ^ 2 + 60)) x ^ 24 := fun u => by
    have v := (F.w074002.w301140 (le_refl (n ^ 2 + 60)) (u.trans (F.w074002.w596892 (by omega) (by omega)))).trans_eq (w466836 ..).symm
    generalize w731930 (2 + (n ^ 2 + 60)) x = y at *
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul ((w604282 3 l₀).trans w) ((Nat.succ_le_succ v).trans
      (by nlinarith : y + 1 ≤ y * y))) 8).trans_eq (by ring)
  have v1 := v u
  have v2 := v u'
  refine le_trans ?_ (((F.w074002.w596892 (k := 1 + 25 * b) (by omega) (by omega)).trans_eq (w466836 (2 + (n ^ 2 + 60)) 2 x).symm).trans
    (F.w074002.w301140 (by omega) le_rfl))
  generalize w731930 (2 + (n ^ 2 + 60)) x = y at *
  have p : 0 < y ^ 24 := pow_pos (by omega) _
  have p' : y ^ 24 * 3 ≤ y ^ 25 := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left (by omega) b)

theorem top : w424917 := fun sp fl _ fr mv w136914 w942729 w589363 F ok n L J M s m sl M0 w654583 l r θ ζ w097175 => by
  have g := ok.w779923.1.tow265480
  have b : w524132 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (w601798 g b).v836415 i := fun i => le_self_add.trans ((w601798 g b).up (Nat.zero_le i))
  have w710186 : ∀ i, v721114 L ((w601798 g b).v836415 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', w630743, w367541⟩ := ok.w253539 n L _ b (w710186 0) J m
  obtain ⟨θ', w097175, back⟩ := mv n L J m J' w630743 M s r θ ζ w097175
  refine back _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ w630743⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : w224615 D ((w601798 g b).v836415 1) := ⟨(w601798 g b).w774495 1, w710186 1, w367541⟩
  have lv : v080436 M ((w601798 g b).v836415 1) := ⟨M0, w654583, l.trans (o 1)⟩
  obtain ⟨S, N, w597550⟩ := w801752 ok.w457948
  have e2 := (w601798 g b).v639272 1
  have u0 : w042989 ((w601798 g b).v836415 1) ≤ (w601798 g b).v836415 2 := (ok.w779923.1.w085608 _).trans e2.ge
  obtain ⟨n1, ⟨k₀, w570428, bs⟩, -, w809400, -⟩ := N.nm D M _ sd lv
  have : w219439 (w601798 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : w219439 (w601798 g b) r 0 := ⟨w097175.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, w456038, ch, w674330, w685942⟩ := w136914 D M k₀ _ _ r θ' _ ζ M0 w654583 bs ((w601798 g b).w774495 2) (w570428.trans u0) (w267204 w097175 (o 2))
  have : w219439 (w601798 g b) k 2 := ⟨w456038⟩
  obtain ⟨α, a1, a2, a3⟩ := G.w710101 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.w779923 D D α 0 M M _ sd sd lv lv a1 (fun _ => w037932 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have w738747 : w671894 ((w601798 g b).v836415 9) (· ∈ w915899 D.X ((S.C D).θ M)) := P.w377051 ((((w673381.v376620 (s := w601798 g b) (P.w377051 gp u0)).comp _
    (fun x => (x, x)) _).v694194 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((w601798 g b).up (by decide))
  have B := ((S.C D).base M M0 w654583).1
  obtain ⟨a', x1, w838305⟩ := w942729 D M _ _ _ M0 w654583 B _ k a ch.hom.1 ch.hom.2 w674330 _ ((w601798 g b).w774495 9) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) w738747
    (P.w377051 w685942 (w411932 g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, w617143, w020316, w209388, -⟩ := fl ((w601798 g b).v836415 19) {z | w123946 ((w601798 g b).v836415 19) z} ((w601798 g b).w774495 19) fun _ => id
  have w574720 : ∀ z, w123946 ((w601798 g b).v836415 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => w209388 ▸ IntermediateField.subset_adjoin _ _ h
  have w374330 := G.w963564 g ok.w779923.2 s b
  have w583709 : 65536 ≤ (w601798 g b).v836415 2 := (w601798 g b).w774495 2
  have w996675 := ok.w996675 D _ M _ sd (w597550 D) lv
  have w040329 := ok.w040329 D _ M _ sd (w597550 D) lv
  beta_reduce at w996675 w040329
  rw [show F ((w601798 g b).v836415 1) = (w601798 g b).v836415 2 from e2.symm] at w996675 w040329
  refine w909447 (w589363 D M _ r _ θ' Θ k _ a' ξ ζ ((w601798 g b).v836415 20) _ _ _ ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩,
    fun y u => G.w864450 (ch.par y u) (w838305 y u), ch.inv⟩ (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) (w802943 w617143 (w411932 g b 19 1 le_rfl)) ?_
    (fun m i => w574720 _ (w802943 ((x1 m).2.2 i) (w411932 g b 9 10 le_rfl)))
    (fr D M _ _ _ M0 w654583 B ξ _ _ w020316.tower_top.isAlgebraic (sp S D M M0 w654583 ξ (w574720 _ (w802943 w809400 (u0.trans (w601798 g b).up)))) w996675 w040329 (by omega)
      (o097893 _ _ _)) fun δ e => w006725 _ δ e (o097893 _ _ _) (w601798 g b).up (o097893 _ _ _) ((o097893 (w601798 g b) _ 99).trans w374330)) (by omega)
    ((o097893 (w601798 g b) _ 99).trans w374330)
  obtain ⟨P, p0, -, p⟩ := w097175.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

end w399838.w909238.w927134
