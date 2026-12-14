import P.M39554
import P.M78622

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.w922160.w374256
open w581521 w399838.K w399838.U.w313887 w909238 w891328 U.v129527 MvPolynomial
attribute [local irreducible] A

theorem w603763 {σ : Type} {P : MvPolynomial σ ℂ} {x y : ℕ} (p : v071449 x P) (l : x ≤ y) : v071449 y P := ⟨p.1.trans l, fun i => w802943 (p.2 i) l⟩
section
variable {D : w063846} {M k r j N m c : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (w473129 D.n)}
theorem w293911 (g2 : w746364) (w606759 : w056619) (w744206 : w199456) {F : ℕ → ℕ} (g : w265480 F) {R : ℕ} (b : w524132 R) {ι : Type} {_ : Fintype ι} {Z : w295602 D.n ℝ → ι → ℂ}
    {η : w295602 D.n ℝ → Fin m → ℂ} {r' l n : ℕ} {w223361 : Fin r' → w196953 D.L D.y₀ → ℂ} {θ' : Fin n → w196953 D.L D.y₀ → ℂ} {w743383 a ζ ζ₁}
    (d1 : w671894 ((w601798 g b).v836415 20) (w547025 D.X η Z)) (ch : w122178 D η w223361 w743383 1 l a) (w399631 : v601406 D.X η fun y => v644959 a (η y)) (w514551 : v601406 D.X Z w743383) (x : v783488.w122178 D)
    (li : AnalyticOnNhd ℂ (fun v => η (x.pt v)) x.Ω ∧ w141077 x.Ω (fun v => η (x.pt v)) ∧ v111648 x.Ω fun v => η (x.pt v))
    (d2 : w671894 ((w601798 g b).v836415 20) (· ∈ w915899 D.X fun y => v644959 a (η y))) (n1 : m ≤ (w601798 g b).v836415 20) (w570428 : Fintype.card ι ≤ (w601798 g b).v836415 20)
    (w074350 : l ≤ (w601798 g b).v836415 20) (mG : w620157 D.L D.y₀ w223361 Γ ((w601798 g b).v836415 20) ζ) (f : Fin n ≃ ι) (w383179 : w620157 D.L D.y₀ θ' (D.w499190 M) ((w601798 g b).v836415 20) ζ₁)
    (w550517 : ∀ y ∈ D.X, v439092 D.L D.y₀ θ' {y} = w915899 {y} fun x => Z x ∘ f) : v033979 D.L D.y₀ w223361 Γ M ((w601798 g b).v836415 40) := by
  have e1 : A 1 ((w601798 g b).v836415 20) ≤ (w601798 g b).v836415 25 := (w411932 g b 20 1 le_rfl).trans (w601798 g b).up
  have e2 : A 90 ((w601798 g b).v836415 25) ≤ (w601798 g b).v836415 35 := (w411932 g b 25 10 le_rfl).trans (w601798 g b).up
  have w694113 : A 9 ((w601798 g b).v836415 35) ≤ (w601798 g b).v836415 36 := (w411932 g b 35 1 le_rfl).trans (w601798 g b).up
  have w033666 : A 20 ((w601798 g b).v836415 36) ≤ (w601798 g b).v836415 39 := (w411932 g b 36 3 le_rfl).trans (w601798 g b).up
  have w574061 : A 9 ((w601798 g b).v836415 39) ≤ (w601798 g b).v836415 40 := (w411932 g b 39 1 le_rfl).trans (w601798 g b).up
  have : w219439 (w601798 g b) m 20 := ⟨n1⟩
  have : w219439 (w601798 g b) (Fintype.card ι) 20 := ⟨w570428⟩
  have : w219439 (w601798 g b) l 20 := ⟨w074350⟩
  have : w219439 (w601798 g b) r' 20 := ⟨mG.card⟩
  obtain ⟨a', x1, w838305⟩ := w555197 x li.1 li.2.1 li.2.2 ch.hom.1 ch.hom.2 w399631 ((w601798 g b).w774495 25) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _)
    (P.w377051 (w314679 ((w601798 g b).w774495 20) (o097893 _ _ _) w570428 d1) e1) (P.w377051 d2 (w601798 g b).up)
  have d3 := w606759 _ ι (Fin r') D.X Z w743383 _ ((w601798 g b).w774495 36) (o097893 _ _ _) (P.w377051 (g2 D (Fin m) ι r' η w223361 w743383 1 l a' Z _ ⟨ch.cone,
    ⟨one_pos, fun m => (x1 m).1⟩, fun y u => G.w864450 (ch.par y u) (w838305 y u), ch.inv⟩ ((w601798 g b).w774495 35) (o097893 _ _ _) (fun m => w603763 (x1 m).2 e2)
    (P.w377051 d1 (w601798 g b).up)) w694113) w514551
  obtain ⟨ξ, w617143, w020316⟩ := w744206 _ ((w601798 g b).w774495 39)
  refine ⟨n, θ', ξ, {P | (∀ i, v071449 ((w601798 g b).v836415 39) (P i)) ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, v644959 P (t • w743383 y) = t' • (Z y ∘ f)},
    w072477 (w020316 _ _ _ _ _ _ _ (w072477 mG (w601798 g b).up)) w574061, w603052.1 (w072477 (w020316 _ _ _ _ _ _ _ (w072477 w383179 (w601798 g b).up)) w574061),
    fun P h i => ⟨w603763 (h.1 i) (w601798 g b).up, fun d => w617143 _ ((h.1 i).2 d)⟩, fun y u x v => ?_⟩
  obtain ⟨z, rfl : z = y, t, t0, rfl⟩ := (ch.cone y u).le v
  obtain ⟨P, p1, p2, w042049⟩ := d3 _ ⟨z, u, t, t0, rfl⟩
  exact ⟨fun P h => (h.2 z u t t0).elim fun t' e => (eq_or_ne t' 0).imp (fun o => by rw [e, o, zero_smul]) fun o => (w550517 z u).ge ⟨z, rfl, t', o, e⟩,
    P ∘ f, ⟨fun i => w603763 (p1 _) w033666, fun y u t o => by
      obtain ⟨t', e⟩ := w042049 y u t o
      exact ⟨t', funext fun i => congrFun e (f i)⟩⟩,
    fun h => p2 (funext (f.surjective.forall.2 fun i => congrFun h i))⟩
variable (M0 : 0 < M) (w654583 : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : v568754.w654877 D M θ k)
include M0 w654583 B wt
theorem w038708 (w510753 : w780759) (re : w672629) (w457948 : w730581) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.w499190 M ≤ D.w499190 1) (z : w524132 c) (l : r + 1 + 0 ≤ c) (l' : k ≤ c)
    (w738747 : w671894 c (· ∈ w915899 D.X θ)) : ∃ (n : ℕ) (f : Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin 0)) (θ' : Fin n → w196953 D.L D.y₀ → ℂ) (ζ : ℂ),
      w620157 D.L D.y₀ θ' (D.w499190 M) (A 20 (A 1 c)) ζ ∧ ∀ y ∈ D.X, v439092 D.L D.y₀ θ' {y} = w915899 {y} fun x => w011396 𝒯 1 (θ x) Fin.elim0 ∘ f := by
  obtain ⟨c2, p2, w538570⟩ := w891328.w374256.triv (D := D) (M := M) (k := k) (j := 1) (θ := θ) z
  have w910061 : 65536 ≤ A 1 c := Nat.le_trans z (w891328.w374256.w053395 c)
  obtain ⟨ζ, w457948⟩ := w457948 (A 1 c) w910061
  obtain ⟨n, l₂, ⟨e⟩⟩ := w891328.w374256.w851177 (𝒯 := 𝒯) (j := 1) (m := 0) z l l'
  obtain ⟨θ', w383179, w550517⟩ := @w457948 D (D.w499190 M) le (k * (1 + 1)) _ (_) (fun y => w011396 𝒯 1 (θ y) Fin.elim0) n e (Nat.mul_pos wt.1 two_pos) l₂
    (w510753 D M k r θ 𝒯 M0 w654583 B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 _ c one_pos z l w738747 p2 c2 w538570)
    (re D M k r θ 𝒯 M0 w654583 B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 one_pos c2)
  exact ⟨n, e, θ', ζ, w383179, w550517⟩
theorem w511153 (w636601 : w435188) (sh : w574885) {F : ℕ → ℕ} {R R' : ℕ} (Q : w561525.w161096 F D R) (h : R ≤ R') (v : w926680.w816164 D Γ R') (le : Γ ≤ D.w499190 M)
    (i0 : Γ.relIndex (D.w499190 M) ≠ 0) (z : w524132 c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.v426578 D, ∃ (u : _ → Fin (Γ.relIndex (D.w499190 M)) → Fin m → ℂ), ∃ o,
      w775528 D M (k * j) u Γ o ∧ w328365 D Γ (k * j) (u · o) :=
  sh D M (k * j) _ Γ le w654583 i0 (fun n f => Q.dim R' h Γ _ n f v)
    (w636601 D M k r θ 𝒯 M0 w654583 B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (w130284 : v783488.w832119) (w636601 : w435188) (w510753 : w780759) (re : w672629) (w457948 : w730581) (sh : w574885) (w942729 : w169621) (w437647 : w001283) (w227644 : w262555) (g1 : w467069) (g2 : w746364)
    (w606759 : w056619) (w744206 : w199456) {F : ℕ → ℕ} (g : w265480 F) {R : ℕ} (b : w524132 R) (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.w499190 M ≤ D.w499190 a)
    (Q : w561525.w161096 F D ((w601798 g b).v836415 1)) (w899098 : v185394 D.L D.y₀ Γ R) (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (w601798 g b).v836415 2) (w570428 : k ≤ (w601798 g b).v836415 2)
    (w738747 : w671894 ((w601798 g b).v836415 9) (· ∈ w915899 D.X θ)) {s r' : ℕ} {Θ : Fin r' → w196953 D.L D.y₀ → ℂ} {ζ : ℂ} (hs : s ≤ R)
    (mG : w620157 D.L D.y₀ Θ (Γ ⊓ D.w499190 M) s ζ) : v033979 D.L D.y₀ Θ (Γ ⊓ D.w499190 M) M ((w601798 g b).v836415 40) := by
  have e0 : A 1 ((w601798 g b).v836415 2) ≤ (w601798 g b).v836415 3 := (w411932 g b 2 1 le_rfl).trans (w601798 g b).up
  have e1 : A 20 ((w601798 g b).v836415 12) ≤ (w601798 g b).v836415 15 := (w411932 g b 12 3 le_rfl).trans (w601798 g b).up
  have e2 : A 9 ((w601798 g b).v836415 15) ≤ (w601798 g b).v836415 20 := (w411932 g b 15 1 le_rfl).trans (w601798 g b).up
  have w694113 : A 1 ((w601798 g b).v836415 15) ≤ (w601798 g b).v836415 16 := (w411932 g b 15 1 le_rfl).trans (w601798 g b).up
  have w033666 : A 20 (A 1 ((w601798 g b).v836415 15)) ≤ (w601798 g b).v836415 20 := (w411932 g b 16 3 w694113).trans (w601798 g b).up
  have w833574 : w671894 ((w601798 g b).v836415 15) (· ∈ w915899 D.X θ) := P.w377051 w738747 (w601798 g b).up
  obtain ⟨T, t1, t2⟩ := w899098.2
  obtain ⟨i0, w674330⟩ := v498322 (Λ := D.w499190 M) fun γ u => t2 γ (((w581521.L.w229411 D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 w674330
  have v := w926680.J.w441847 (D := D) w581521.L.w229411 M0
  rw [inf_eq_left.2 (le 3 w654583)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.w499190 M) (D.w499190 M) (D.w499190 3) inf_le_right (le 3 w654583)
  obtain ⟨j, w626790⟩ : ∃ j, j = s.factorial * A 1 ((w601798 g b).v836415 2) := ⟨_, rfl⟩
  have ja : A 1 ((w601798 g b).v836415 2) ≤ j := (Nat.le_mul_of_pos_left _ s.factorial_pos).trans w626790.ge
  have w271445 : 0 < j := (Nat.zero_le _).trans_lt ((w891328.w374256.w230821 _).trans_le ja)
  have : w219439 (w601798 g b) s 0 := ⟨hs⟩
  have : w219439 (w601798 g b) r' 0 := ⟨mG.card.trans hs⟩
  have : w219439 (w601798 g b) M 0 := ⟨l⟩
  have : w219439 (w601798 g b) D.n 0 := ⟨l'⟩
  have : w219439 (w601798 g b) r 2 := ⟨n1⟩
  have : w219439 (w601798 g b) k 2 := ⟨w570428⟩
  have a0 : s.factorial * (w601798 g b).v836415 3 ≤ (w601798 g b).v836415 4 := o097893 _ _ _
  have : w219439 (w601798 g b) j 4 := ⟨w626790.le.trans ((Nat.mul_le_mul_left _ e0).trans a0)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (w601798 g b).v836415 3 := o097893 _ _ _
  obtain ⟨m, m1, u, q, w321856, w277002⟩ := w511153 M0 w654583 B wt w636601 sh Q (R' := (w601798 g b).v836415 3) (w601798 g b).up ⟨inf_le_right.trans (le 3 w654583),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (w674330.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((w601798 g b).w774495 2) (o097893 _ _ _) n1 w570428 ja
  generalize (Γ ⊓ D.w499190 M).relIndex (D.w499190 M) = N at u q w321856 w277002 w674330
  have : w219439 (w601798 g b) N 0 := ⟨w674330.trans t1⟩
  have a2 : (w601798 g b).v836415 4 * (k * j + 1) ^ D.n ≤ (w601798 g b).v836415 9 := o097893 _ _ _
  have : w219439 (w601798 g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((w601798 g b).v639272 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (w601798 g b).v836415 12 := o097893 _ _ _
  have w560602 : r + j + m ≤ (w601798 g b).v836415 15 := o097893 _ _ _
  have w531508 : F ((w601798 g b).v836415 1) ≤ (w601798 g b).v836415 12 := ((w601798 g b).v639272 1).ge.trans (w601798 g b).up
  obtain ⟨Φ, u', q', p1, c1, w628036, w925231⟩ := w942729 D M k r θ 𝒯 M0 w654583 B wt j N m u _ q _ ((w601798 g b).w774495 12) a3
    (w561525.w893988 (Q.gen _ le_rfl M ⟨M0, w654583, o097893 _ _ _⟩) w531508) (P.w377051 w738747 (w601798 g b).up) w321856 w277002
  have w142267 : s + k * j ≤ (w601798 g b).v836415 15 := o097893 _ _ _
  have a7 : r + 1 ≤ (w601798 g b).v836415 15 := o097893 _ _ _
  obtain ⟨w743383, t, a, l1, ch, w399631, d2, w514551⟩ := w227644 D M k r θ 𝒯 M0 w654583 B wt one _ inf_le_right j m (u' · q') r' Θ s _ ζ w271445 ⟨_, w626790⟩ ((w601798 g b).w774495 15) w142267 w925231
    (w628036.2.imp fun _ h y u => (norm_le_pi_norm _ q').trans (h y u)) mG
  obtain ⟨n, f, θ', ζ₁, w383179, w550517⟩ := w038708 M0 w654583 B wt w510753 re w457948 one (le 1 (one_dvd M)) ((w601798 g b).w774495 15) a7 (o097893 _ _ _) w833574
  obtain ⟨x, -⟩ := w130284 D
  have d1 := P.w377051 (g1 D M k r θ 𝒯 M0 w654583 B wt j N m u' _ q' Φ _ ((w601798 g b).w774495 15) w560602 w833574 (w603763 p1 e1) c1 w628036) e2
  exact w293911 g2 w606759 w744206 g b d1 ch w399631 w514551 x (w437647 D M k r θ 𝒯 M0 w654583 B wt j N m u' _ q' w271445 c1 w925231 x) (P.w377051 d2 e2) (o097893 _ _ _) (o097893 _ _ _)
    (l1.trans (w601798 g b).up) (w072477 mG (o097893 _ _ _)) f (w072477 w383179 w033666) w550517
end
theorem v224196 (w130284 : v783488.w832119) : w161625 := fun w636601 w510753 re w457948 sh w942729 w437647 w227644 g1 g2 w606759 w744206 F ok al n L J M s m sl M0 w654583 l Γ w899098 r' Θ ζ mG => by
  have g := ok.w779923.1.tow265480
  have b : w524132 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (w601798 g b).v836415 i := fun i => le_self_add.trans ((w601798 g b).up (Nat.zero_le i))
  have w710186 : ∀ i, v721114 L ((w601798 g b).v836415 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', w630743, w367541⟩ := ok.w253539 n L _ b (w710186 0) J m
  rw [← w085445 (w126603 L w630743)] at mG ⊢
  obtain ⟨w223361, w383109, back⟩ := v481252 w630743 Θ
  replace mG := (w383109 ..).2 mG
  have a0 : (w601798 g b).v836415 40 + 1 ≤ (w601798 g b).v836415 99 := o097893 _ _ _
  refine ⟨(w601798 g b).v836415 40, a0.trans (G.w963564 g ok.w779923.2 s b), o 40, (w601798 g b).w774495 40, back _ _ _ ?_⟩
  clear w383109 back a0
  replace w899098 : v185394 L J' Γ s := by
    unfold v185394 at w899098 ⊢
    rwa [w975816 (w126603 L w630743)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ w630743⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : w224615 D ((w601798 g b).v836415 1) := ⟨(w601798 g b).w774495 1, w710186 1, w367541⟩
  have lv : v080436 M ((w601798 g b).v836415 1) := ⟨M0, w654583, l.trans (o 1)⟩
  obtain ⟨S, N, w597550⟩ := w801752 ok.w457948
  have e2 := (w601798 g b).v639272 1
  have u0 : w042989 ((w601798 g b).v836415 1) ≤ (w601798 g b).v836415 2 := (ok.w779923.1.w085608 _).trans e2.ge
  obtain ⟨n1, ⟨k, w570428, -, w450000, w357546, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : w219439 (w601798 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.w710101 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.w779923 D D α 0 M M _ sd sd lv lv a1 (fun _ => w037932 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have w738747 : w671894 ((w601798 g b).v836415 9) (· ∈ w915899 D.X ((S.C D).θ M)) := P.w377051 ((((w673381.v376620 (s := w601798 g b) (P.w377051 gp u0)).comp _
    (fun x => (x, x)) _).v694194 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((w601798 g b).up (by decide))
  have B := ((S.C D).base M M0 w654583).1
  have w109143 := fun γ => ((w581521.L.w229411 D M).1 γ).1
  have le : ∀ a, a ∣ M → D.w499190 M ≤ D.w499190 a := fun a d γ u =>
    ((w581521.L.w229411 D a).1 γ).2 ⟨(w109143 γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((w109143 γ u).2 i j)⟩
  have wt : v568754.w654877 D M ((S.C D).θ M) k := ⟨w450000, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨w964983.P.w887782 (w813371.w029398 w357546 p).1 e, fun γ u y v => by
    rw [e y v, e _ ((w109143 γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (w813371.w029398 w357546 p).2 γ u y v⟩⟩⟩
  exact mid M0 w654583 B wt w130284 w636601 w510753 re w457948 sh w942729 w437647 w227644 g1 g2 w606759 w744206 g b one le (al D _ sd).1 ⟨w899098.1, w899098.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩
    (l.trans (o 0)) (w710186 0).1 (n1.trans u0) (w570428.trans u0) w738747 (o 0) mG

end w399838.w922160.w374256
