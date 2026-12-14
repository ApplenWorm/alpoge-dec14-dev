import P.M34877
import P.M44305
import P.M35156
import P.M76325
import P.M72322
import P.M32620

set_option autoImplicit false
noncomputable section
namespace w837530.w944558
attribute [local irreducible] w299695.E w299695.w731930
open w399838 (w265480 w123946 w224615)
open w299695 (w524132 E Le w633640)
open w299695.U (A)
theorem v952775 {F : ℕ → ℕ} (g : w265480 F) (hF : ∀ R, w399838.w524132 R → F R ≤ ack 11 R) {s g₀ g' r R M b δ : ℕ} (hR : R = E 8 (F (F (s + 65536))))
    (l : g₀ + r ≤ R) (l' : g' ≤ R) (hM : M = (E 9 (g₀ + g' + 65536) + F R).factorial)
    (hb : b ≤ ((r + 0) * (r + 0) + 1) * M ^ (g₀ + g' + (g₀ + g'))) : ack 6 (F (ack 6 (ack 8 (F (ack 6 (δ + F (R + M)) + R + M) + M +
      (r + 0)) + (b + 65536)) + R + M) + F (R + M)) ≤ ack 14 (δ + s + 1) := by
  refine le_trans ?_ ((ack_le_ack (show 12 ≤ 13 by norm_num) ((lt_ack_right 10 _).le.trans ((w399838.B.fin (δ + s)).trans
    ((ack_succ_right_le_ack_succ_left 12 _).trans (ack_le_ack (show 13 ≤ 13 + 1 by norm_num) le_rfl))))).trans_eq (ack_succ_succ 13 _).symm)
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  obtain ⟨w279451, d, t⟩ : w524132 x ∧ δ ≤ x ∧ s + 65536 ≤ x := ⟨(Nat.le_add_left _ _).trans_eq hx, by omega, by omega⟩
  rw [hx]
  have f : ∀ {k a}, A 6 x k a → A 6 x (k + 1) (F a) := fun h => (g.mono h).trans ((hF _ (A.w641148 w279451)).trans (w299695.U.w118797 11 le_rfl))
  have a0 : A 6 x 18 R := hR.trans_le (w399838.B.w712124 w279451 (f (f (A.v570375 (k := 0) t))) 8)
  have w412269 : A 6 x 20 (g₀ + g' + 65536) :=
    A.v602622 w279451 (Le.add (Le.add (Le.v570375 ((Nat.le_of_add_right_le l).trans a0)) (Le.v570375 (l'.trans a0))) Le.v952775)
  have w955566 : A 6 x 38 (E 9 (g₀ + g' + 65536)) := w399838.B.w712124 w279451 w412269 9
  have am : A 6 x 40 M := hM.trans_le (A.v602622 w279451 (Le.v576702 (Le.add (Le.v570375 w955566) (Le.v570375 (f a0).mono))))
  have ad : ∀ k {a}, A 6 x (40 + k) a → A 6 x (40 + k + 2 + 1) (F (a + R + M)) := fun k _ h =>
    f (A.v602622 w279451 (Le.add (Le.add (Le.v570375 h) (Le.v570375 (a0.mono (by omega)))) (Le.v570375 (am.mono (by omega)))))
  have a1 : A 6 x 43 (F (R + M)) := f (A.v602622 w279451 (Le.add (Le.v570375 a0.mono) (Le.v570375 am)))
  have a3 : A 6 x 49 _ := ad 6 ((A.v602622 w279451 (Le.add (Le.v570375 (A.v570375 d)) (Le.v570375 a1))).v350253 (r := 6))
  have ar : A 6 x 40 (r + 0) := (Nat.le_of_add_left_le l).trans a0.mono
  have w560602 : A 6 x 52 _ := (A.v602622 w279451 (Le.add (Le.add (Le.v570375 a3) (Le.v570375 am.mono)) (Le.v570375 ar.mono))).v350253 (r := 8)
  have w877789 : A 6 x 40 (g₀ + g') := (Nat.le_add_right _ _).trans w412269.mono
  have w085426 : A 6 x 42 b := hb.trans (A.v602622 w279451 (Le.mul (Le.add (Le.mul (Le.v570375 ar) (Le.v570375 ar)) Le.v952775)
    (Le.pow (Le.v570375 am) (Le.add (Le.v570375 w877789) (Le.v570375 w877789)))))
  have w142267 : A 6 x 58 _ := ad 15 ((A.v602622 w279451 (Le.add (Le.v570375 w560602) (Le.add (Le.v570375 w085426.mono) (Le.v458496 le_rfl)))).v350253 (r := 6))
  exact ((A.v602622 w279451 (Le.add (Le.v570375 w142267) (Le.v570375 a1.mono))).v350253 (r := 6)).mono
open Matrix w581521 w175273
variable {n R R' : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {Γ : Subgroup (w473129 n)}
theorem ht {x : Fin n → ℚ} (h : w384056 R x) (l : R ≤ R') : w384056 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem v036057 {V} (h : v468098 D μ₀ Γ R V) (l : R ≤ R') : v468098 D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem w375114 {C C' : ℕ → ℕ} (h : w931419 D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : w931419 D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨v036057 z.1 (l δ), z.2⟩⟩⟩
theorem w750059 (h : v721114 D R) (l : R ≤ R') : v721114 D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem v498322 (h : v185394 D μ₀ Γ R) (l : R ≤ R') : v185394 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem v599770 {K : Type} [CommRing K] {z : K} (h : w123946 R z) (l : R ≤ R') : w123946 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : w063846} (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => v599770 (h.2.2 j) l⟩
theorem w537118 {g : ℕ} {B : w892357 g} (h : w753068 B R) (l : R ≤ R') : w753068 B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => v599770 (h.2.2.2 x y z) l⟩
theorem w302158 {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {e : v200799 D μ₀ r B 𝔲} (h : w350125 e R) (l : R ≤ R') : w350125 e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨w750059 a l, b.trans l, w537118 c l, fun x y => v599770 (d x y) l, fun x y z => v599770 (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem w305471 (w085240 : w399838.K.w061500) {D : w063846} (h : w224615 D R) (l : R < R') : w399838.B.w623087 D R' :=
  ⟨(sd h l.le).1, (sd h l.le).2.1, D.y₀, mem_connectedComponentIn D.mem, fun i => by
    obtain ⟨P, a, b, c, d⟩ := h.2.2 (i, ())
    have := (w085240 R (algebraMap ℝ ℂ (D.y₀ i)) ⟨P, a, b, c, by
      rw [Polynomial.aeval_algebraMap_apply, show Polynomial.aeval (D.y₀ i) P = 0 from d, map_zero]⟩).1
    rw [norm_algebraMap'] at this
    exact this.trans (by exact_mod_cast l)⟩
theorem snd (u : w481439) (go : w056784.w638137) (al : w228282.w824166 6) {g M : ℕ} (lv : w056784.v080436 6 g M) (r : ℕ) :
    (∃ 𝒯, w810138.F.v827334 (w228282.w982834 g r) (w228282.co M) 𝒯) ∧ w810138.F.w755641 (w228282.w982834 g r) (w810138.F.w357546 (w228282.co M)) (w228282.w018871.w014075 M) := by
  have w113447 := (go g M lv).good
  obtain ⟨⟨𝒯, w457948⟩, -⟩ := u.b.w409611 g r M _ _ w113447
  obtain ⟨D₀, ε, -, d⟩ := w056784.v542856.w775107 u.l.w556812 (u.b.w860498 g r M _ _ w113447) w457948
  have w415444 : w810138.F.w755641 _ (w810138.F.w704162 D₀.θ Set.univ) _ := (u.G.f.w913482 _ _ _ _ _ _ _ _ _ D₀.model (al g M lv r ⊥ D₀).1).1
  rw [w228282.w018871.w122194 ε d] at w415444
  exact ⟨⟨𝒯, w457948⟩, w415444⟩
theorem w343034 (u : w481439) (go : w056784.w638137) (al : w228282.w824166 6) (on : w174642.w242089) (w085240 : w399838.K.w061500) : w882056 :=
    fun w813419 sat w899098 bal w464428 F w779923 hF emb w511153 mp up w807418 n D μ₀ Γ s h₀ h₁ h₂ h₃ => by
  have lt := w576097 w779923
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (w750059 h₁ (Nat.le_add_right _ _))
  obtain ⟨m₀, c₀, s2⟩ := w511153 n D μ₀ h₀ g r B 𝔲 e h₃ _ s1
  obtain ⟨g', m, c, q, q0, w087246, cs, w283160⟩ := bal B.D g m₀ c₀ _ (w305471 w085240 s1.2.2.1.1 (lt _)) s2
  choose! τ w384715 using on g' _ m _ _ c B.D.mem
  replace s1 := w302158 s1 ((lt _).le.trans (w633640 8 _))
  have w575353 := (lt (s + 65536)).le.trans ((lt _).le.trans (w633640 8 _))
  generalize hR : w299695.E 8 (F (F (s + 65536))) = R at s1 w575353 w087246 cs
  obtain ⟨M, hM⟩ : ∃ M, M = (w299695.E 9 (g + g' + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, w056784.v080436 k (g + g') M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((w299695.w848451 l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  obtain ⟨Λ, lb, w674330, m1⟩ := mp n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs w384715 q0 w087246 w283160 (lv 9 le_rfl)
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨⟨𝒯, w457948⟩, w415444⟩ := snd u go al (lv 6 (by norm_num)) (r + 0)
  have w097175 : Monotone fun δ => F (δ + R + M) := fun _ _ l => w779923.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := w813419 n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ (fun δ => ack 8 (δ + M + (r + 0))) lb.1 w457948 w415444 m1 (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) w097175 (fun x => (by omega : x ≤ x + R + M).trans (lt _).le)
    (w807418 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs w384715 q0 w087246 w283160 (lv 9 le_rfl) Λ lb m1)
    (up n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs w384715 q0 w087246 w283160 (lv 9 le_rfl) Λ lb) fun δ V v =>
      let ⟨ω, w, a, b, c⟩ := w464428 _ M (lv 9 le_rfl) _ δ V v
      have w := (Nat.le_mul_self ω).trans w
      ⟨a, b.trans w, fun W o i => (c W o i).imp fun _ p => ⟨p.1, w399838.B.w357546 p.2.1 w, p.2.2⟩⟩
  exact w375114 (w899098 n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (w575353.trans r1)) (w750059 s1.1 r1) w674330 (v498322 h₂ (by omega))
    (fun _ _ l => w097175 (ack_mono_right 6 (Nat.add_le_add_right (ack_mono_right 8 (Nat.add_le_add_right (Nat.add_le_add_right (w097175 l) _) _)) _)))
    (sat n D μ₀ h₀ Λ _ lb.1 k)) fun δ => v952775 w779923 hF hR.symm s1.2.1 cs.1 hM (w056784.v542856.w873003 _ _ _)
end w837530.w944558
