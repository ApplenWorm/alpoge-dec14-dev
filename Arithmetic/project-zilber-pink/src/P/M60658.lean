import P.M76546
import P.M97312
import P.M90223
import P.M12715

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.w881619.w374256
open w581521 w399838.K w399838.U.w313887 w399838.F.w074002 w909238 Matrix

theorem w910803 {c x κ κ' : ℕ} (n δ e : ℕ) (h : c ≤ κ') (h' : x ≤ w131897 n κ' δ e) (l : κ' + 1 ≤ κ) : c * x ≤ w131897 n κ δ e := by
  have u : ∀ m x, w731930 m x < w731930 m (x + 1) := fun m x => m.rec x.lt_succ_self fun _ => Nat.pow_lt_pow_right one_lt_two
  have v : ∀ m x, w731930 (m + 2) x * w731930 (m + 2) x ≤ w731930 (m + 2) (x + 1) := fun m x => by
    change 2 ^ 2 ^ w731930 m x * 2 ^ 2 ^ w731930 m x ≤ 2 ^ 2 ^ w731930 m (x + 1)
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (u m x))
  exact (Nat.mul_le_mul (h.trans (le_add_self.trans (F.w074002.w765902 _ _))) h').trans ((v (n ^ 2 + 97) _).trans (w604282 _ (by omega)))
theorem w580305 {n r M s a b : ℕ} {L : w148367 n} {J} {θ : Fin r → w196953 L J → ℂ} {ζ C} (h : w222283 L J θ M s ζ C a) (p : 0 < a) (l : a ≤ b) :
    w222283 L J θ M s ζ C b := fun Γ u V w r' Θ δ d e K e0 k z c c' => let ⟨a1, a2, a3⟩ := h Γ u V w r' Θ δ d e K e0 k z c c'
  ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
    rw [← Nat.cast_mul]
    rcases (C δ 1 * d).eq_zero_or_pos with y | y
    · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩
theorem v453658 {D : w063846} (M : ℕ) {Γ : Subgroup (w473129 D.n)} (h : ∀ γ ∈ Γ, w323984 D.L D.y₀ γ) :
    ∃ Λ, D.w499190 M ≤ Λ ∧ Λ ≤ D.w499190 1 ∧ ∀ T, w059429 (D.w499190 M) (w059429 Γ T) = w059429 Λ T := by
  have one : ∀ γ, γ ∈ D.w499190 1 ↔ w323984 D.L D.y₀ γ := fun γ => ((L.w229411 D 1).1 γ).trans (and_iff_left fun i j => by simp)
  have le : D.w499190 M ≤ D.w499190 1 := fun β b => (one β).2 (((L.w229411 D M).1 β).1 b).1
  have nm : ∀ γ ∈ Γ, ∀ β ∈ D.w499190 M, γ * β * γ⁻¹ ∈ D.w499190 M := fun γ a β b => ((L.w229411 D M).1 _).2
    ⟨(one _).1 (mul_mem (mul_mem ((one γ).2 (h γ a)) (le b)) (inv_mem ((one γ).2 (h γ a)))), fun i j => by
      rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul], mul_apply]
      refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
      rw [mul_apply]
      exact Finset.dvd_sum fun l _ => ((((L.w229411 D M).1 β).1 b).2 l k).mul_left _⟩
  have am : ∀ (a b : w473129 D.n) x, v089970 (a * b) x = v089970 a (v089970 b x) := fun a b x =>
    (congrArg (· *ᵥ x) (L.w283727 a b)).trans (mulVec_mulVec ..).symm
  refine ⟨{ carrier := {g | ∃ γ ∈ Γ, g * γ⁻¹ ∈ D.w499190 M}
            mul_mem' := fun ⟨γ, u, p⟩ ⟨δ, v, q⟩ => ⟨γ * δ, mul_mem u v, by simpa [mul_assoc] using mul_mem p (nm γ u _ q)⟩
            one_mem' := ⟨1, one_mem _, by simp⟩
            inv_mem' := fun ⟨γ, u, p⟩ => ⟨γ⁻¹, inv_mem u, by simpa [mul_assoc] using nm γ⁻¹ (inv_mem u) _ (inv_mem p)⟩ },
    fun β b => ⟨1, one_mem _, by simpa using b⟩, fun g ⟨γ, u, p⟩ => by simpa using mul_mem (le p) ((one γ).2 (h γ u)), fun T => Set.ext fun y =>
      ⟨fun ⟨β, b, _, ⟨γ, u, x, m, rfl⟩, e⟩ => ⟨β * γ, ⟨γ, u, by simpa using b⟩, x, m, e.trans (am ..).symm⟩,
        ?_⟩⟩
  rintro ⟨g, ⟨γ, u, p⟩, x, m, e⟩
  exact ⟨_, p, _, ⟨γ, u, x, m, rfl⟩, by rw [e, ← am, inv_mul_cancel_right]⟩

theorem top : w424917 := fun sp fr w136914 w942729 mv tr w441847 w368920 cm F ok w293067 eq n L J M s m sl M0 w654583 l r θ ζ w097175 => by
  have g := ok.w779923.1.tow265480
  have b : w524132 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (w601798 g b).v836415 i := fun i => le_self_add.trans ((w601798 g b).up (Nat.zero_le i))
  have w710186 : ∀ i, v721114 L ((w601798 g b).v836415 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', w630743, w367541⟩ := ok.w253539 n L _ b (w710186 0) J m
  obtain ⟨θ', w097175, back⟩ := mv n L J m J' w630743 M s r θ ζ w097175
  refine back _ _ _ ?_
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
  obtain ⟨-, -, ξ, w617143, w020316, w209388, -⟩ := K.v783589.w397363 ((w601798 g b).v836415 19) {z | w123946 ((w601798 g b).v836415 19) z} ((w601798 g b).w774495 19) fun _ => id
  have w574720 : ∀ z, w123946 ((w601798 g b).v836415 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => w209388 ▸ IntermediateField.subset_adjoin _ _ h
  have w374330 := G.w963564 g ok.w779923.2 s b
  have w583709 : 65536 ≤ (w601798 g b).v836415 2 := (w601798 g b).w774495 2
  have w996675 := ok.w996675 D _ M _ sd (w597550 D) lv
  have w040329 := ok.w040329 D _ M _ sd (w597550 D) lv
  beta_reduce at w996675 w040329
  rw [show F ((w601798 g b).v836415 1) = (w601798 g b).v836415 2 from e2.symm] at w996675 w040329
  have ch' : w122178 D _ θ' Θ k (k₀ - 1) a' := ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩, fun y u => G.w864450 (ch.par y u) (w838305 y u), ch.inv⟩
  have sc := sp S D M M0 w654583 ξ (w574720 _ (w802943 w809400 (u0.trans (w601798 g b).up)))
  have : w219439 (w601798 g b) s 0 := ⟨o 0⟩
  have : w219439 (w601798 g b) M 0 := ⟨l.trans (o 0)⟩
  have : w219439 (w601798 g b) D.n 0 := ⟨(w710186 0).1⟩
  have : w219439 (w601798 g b) k₀ 2 := ⟨w570428.trans u0⟩
  refine ⟨w580305 (w441847 D M s r θ' ζ ((w601798 g b).v836415 2) ((w601798 g b).v836415 10) _ _ _ M0 w654583 w097175 (e2 ▸ (w293067 D _ sd).2.2 1 one_pos (o097893 _ _ _)) (o097893 _ _ _) (by omega)
    (tr D M _ _ _ M0 w654583 B r θ' Θ k _ a' ξ ((w601798 g b).v836415 20) _ _ ch' (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _) (w802943 w617143 (w411932 g b 19 1 le_rfl))
      (fun m i => w574720 _ (w802943 ((x1 m).2.2 i) (w411932 g b 9 10 le_rfl))) (fun σ f y u => (sc.w670872 σ f y u).imp fun _ c => c.1.2)
      (fr D M _ _ _ M0 w654583 B ξ _ _ w020316.tower_top.isAlgebraic sc w996675 w040329 (by omega) (o097893 _ _ _)))
    fun δ e => w910803 (κ' := (w601798 g b).v836415 30) _ δ e (o097893 _ _ _) (w927134.w006725 _ δ e (o097893 _ _ _) (w601798 g b).up (o097893 _ _ _) (o097893 _ _ _))
      ((o097893 (w601798 g b) _ 99).trans w374330)) (by omega) ((o097893 (w601798 g b) _ 99).trans w374330), fun Γ ar T => ⟨fun ω ⟨E, c, d, t⟩ => ?_, cm D M Γ M0 ar T⟩⟩
  have b' : w524132 (ω + s + 65536) := le_add_self
  have up : ∀ i, (w601798 g b).v836415 i ≤ (w601798 g b').v836415 i := fun i => g.mono.iterate i (show s + 65536 ≤ ω + s + 65536 by omega)
  have o' : ω ≤ (w601798 g b').v836415 1 := (show ω ≤ ω + s + 65536 by omega).trans ((w601798 g b').up (Nat.zero_le 1))
  have w603763 : ∀ {σ} {P : MvPolynomial σ ℂ} {x y}, v071449 x P → x ≤ y → v071449 y P := fun p l => ⟨p.1.trans l, fun i => w802943 (p.2 i) l⟩
  obtain ⟨Λ, u, v, w⟩ := v453658 M ar.1
  obtain ⟨𝒢, g1, g2⟩ := eq D _ M _ (w899648 sd (up 1)) (w597550 D) ⟨M0, w654583, lv.2.2.trans (up 1)⟩ Λ u v (w059429 (D.w499190 M) T)
    ⟨E, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d, (congrArg _ t).trans (w _)⟩
  obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := w368920 D _ r _ θ' Θ k _ a' ((w601798 g b').v836415 20) _ ch' ((w601798 g b').w774495 20) ((o097893 _ _ 20).trans (up 20))
    ((o097893 _ _ 20).trans (up 20)) ((o097893 _ _ 20).trans (up 20)) (fun m => w603763 (x1 m).2 ((w411932 g b 9 11 le_rfl).trans (up 20)))
    (P.w377051 w738747 ((o097893 _ _ 20).trans (up 20))) ⟨𝒢, fun P h => w603763 (g1 P h) (((w601798 g b').v639272 1).ge.trans (w601798 g b').up), g2⟩
  have e := ((w411932 (k := 60) g b' 20 7 le_rfl).trans (w601798 g b').up).trans (G.w963564 g ok.w779923.2 (ω + s) b')
  have z : ∀ {σ} {P : MvPolynomial σ ℤ}, w117227 _ P → w117227 _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
  exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩

end w399838.w881619.w374256
