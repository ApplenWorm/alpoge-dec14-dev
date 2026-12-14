import P.M34877
import P.M44305
import P.M67266

set_option autoImplicit false
noncomputable section
namespace w837530.w092640
attribute [local irreducible] w299695.E w299695.w731930
open w399838 (w265480 w123946 w224615 w524132 A)
open w299695 (E)
section
variable {F : ℕ → ℕ} {x i j a b : ℕ}
def L (F : ℕ → ℕ) (x i a : ℕ) : Prop := a ≤ F^[i] x
theorem w075445 (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (ack_succ_right_le_ack_succ_left m (n + k)).trans ((ih (m + 1)).trans_eq (by rw [Nat.add_right_comm]; rfl))
variable (g : w265480 F)
include g
theorem L.w097175 (h : L F x i a) (l : i ≤ j := by norm_num) : L F x j a := le_trans h (w805401 g l x)
theorem L.up (h : L F x i a) : L F x (i + 1) (F a) := w922984 g h
theorem L.v799560 (h : L F x i a) : L F x (i + 1) (A 1 a) := ((w599283 (by norm_num) a).trans (g.le a)).trans (h.up g)
theorem L.v512875 (h : L F x i a) (h' : L F x j b) {c : ℕ} (l : ∀ y, a ≤ y → b ≤ y → c ≤ (y + 3) ^ (y + 3)) : L F x (max i j + 1) c :=
  (l _ (h.w097175 g (le_max_left i j)) (h'.w097175 g (le_max_right i j))).trans
    (((w399838.N.v791119 _).trans (w399838.N.w641148 _)).trans (L.v799560 g (le_refl (F^[max i j] x))))
theorem L.w613781 (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a ^ b) := h.v512875 g h' fun y u v =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem L.v665522 (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a * b) := h.v512875 g h' fun y u v =>
  le_trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.ad (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a + b) := h.v512875 g h' fun y u v =>
  le_trans (by nlinarith) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.v761038 (h : L F x i a) : L F x (max i i + 1) a.factorial := le_trans (Nat.factorial_le_pow a) (h.w613781 g h)
theorem fin (hF : ∀ R, w524132 R → F R ≤ ack 23 R) (w279451 : w524132 x) (i : ℕ) : F^[i] x ≤ ack 24 (x + i) := by
  induction i with
  | zero => exact (lt_ack_right 24 x).le
  | succ i ih =>
    have e : ack 24 (x + (i + 1)) = ack 23 (ack 24 (x + i)) := ack_succ_succ 23 _
    rw [Function.iterate_succ_apply', e]
    exact (g.mono ih).trans (hF _ (le_trans w279451 ((Nat.le_add_right x i).trans (lt_ack_right 24 _).le)))
theorem v952775 (hF : ∀ R, w524132 R → F R ≤ ack 23 R) {s g₀ r R M R₂ δ : ℕ} (hR : R = F (s + 65536)) (l : g₀ + r ≤ R)
    (hM : M = (E 9 (g₀ + 65536) + F R).factorial) (bM : w524132 M) (h₂ : R₂ = E 95 M + R) (hb : b ≤ (r * r + 1) * M ^ (g₀ + g₀) * F R₂) :
    A 1 (F (A 1 (F (F (A 1 (δ + F (R + M)) + R₂) + R₂) + (b + 65536)) + R₂) + F (R + M)) ≤ ack 26 (δ + s + 1) := by
  have t : δ + s + 65536 + 19 ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (w075445 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  have e : ack 26 (δ + s + 1) = ack 25 (ack 26 (δ + s)) := ack_succ_succ 25 _
  rw [e]
  refine le_trans ?_ ((fin g hF (Nat.le_add_left _ (δ + s)) 19).trans (ack_le_ack (by norm_num) t))
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  rw [hx]
  have d : L F x 0 δ := show δ ≤ x by omega
  have n : L F x 0 65536 := show 65536 ≤ x by omega
  have n1 : L F x 0 1 := show 1 ≤ x by omega
  have w604354 : L F x 1 R := hR ▸ L.up g (i := 0) (show s + 65536 ≤ x by omega)
  have w412269 : L F x 1 g₀ := (Nat.le_of_add_right_le l).trans w604354
  have ar : L F x 1 r := (Nat.le_of_add_left_le l).trans w604354
  have a3 : L F x 3 (E 9 (g₀ + 65536)) := w029068 g (Nat.le_add_left _ _) ((w412269.ad g n).w097175 g (j := 2))
  have w243174 : L F x 5 M := hM ▸ ((a3.ad g (w604354.up g)).v761038 g).w097175 g
  have w142267 : L F x 6 (E 95 M) := w029068 g bM w243174
  have a2 : L F x 7 R₂ := h₂ ▸ (w142267.ad g w604354).w097175 g
  have w085426 : L F x 9 b := le_trans hb ((((((ar.v665522 g ar).ad g n1).v665522 g (w243174.w613781 g (w412269.ad g w412269))).v665522 g (a2.up g))).w097175 g (j := 9))
  have a7 : L F x 7 (F (R + M)) := ((w604354.ad g w243174).up g).w097175 g
  have w747348 : L F x 13 _ := (((((((d.ad g a7).v799560 g).ad g a2).up g).ad g a2).up g)).w097175 g
  exact (((((((w747348.ad g (w085426.ad g n)).v799560 g).ad g a2).up g).ad g a7).v799560 g)).w097175 g (j := 19)
end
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
theorem w873003 (g r M : ℕ) : Fintype.card (w228282.w247873 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem w812365 : w408297 := fun lm w813419 w741975 sat w899098 F S g1 hF nm emb grp w318025 all n D μ₀ Γ s h₀ h₁ h₂ => by
  have w779923 : w265480 F := g1.tow265480
  have lt := w576097 w779923
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (w750059 h₁ (Nat.le_add_right _ _))
  have w575353 := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 w575353
  obtain ⟨M, hM⟩ : ∃ M, M = (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, w056784.v080436 k g M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((w299695.w848451 l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  have lR := (lt R).le
  have m0 := (lv 9 le_rfl).1
  have w894543 : 3 ∣ M := (Nat.dvd_factorial (by norm_num) (by omega)).trans hM.symm.dvd
  have bM : w524132 M := le_trans (show 65536 ≤ E 9 (g + 65536) + F R by omega) ((Nat.self_le_factorial _).trans_eq hM.symm)
  obtain ⟨Λ, gp, w674330⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨R₂, h2⟩ : ∃ R₂, R₂ = E 95 M + R := ⟨_, rfl⟩
  have w079641 : R ≤ R₂ := by omega
  have w066881 : M ≤ R₂ := (w299695.w633640 95 M).trans (by omega)
  have s2 := w302158 s1 w079641
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 w894543).1
  obtain ⟨w415444, mp, du⟩ := w741975 n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨w807418, up⟩ := du _ (w318025 n D μ₀ h₀ g r B 𝔲 e R₂ M Λ s2 (lv 9 le_rfl) w066881 gp)
  obtain ⟨𝒯, w457948⟩ := L.mod
  have w097175 : Monotone fun δ => F (δ + R₂) := fun _ _ l => w779923.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := w813419 n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ _ gp.1 w457948 w415444 mp (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) w097175 (fun x => (Nat.le_add_right _ _).trans (lt _).le) w807418 up
    (all g r M R₂ B (lv 9 le_rfl) ⟨by omega, s2.2.1⟩ s2.2.2.1)
  refine w375114 (w899098 n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (w575353.trans r1)) (w750059 s1.1 r1) w674330 (v498322 h₂ (by omega))
    (fun _ _ l => w097175 (ack_mono_right 6 (Nat.add_le_add_right (w097175 (w097175 l)) _)))
    (sat n D μ₀ h₀ Λ _ gp.1 k)) fun δ => v952775 w779923 hF hR.symm s1.2.1 hM bM h2 ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (w873003 _ _ _) (nm.nm _ M R₂ s2.2.2.1.1 ⟨m0, w894543, w066881⟩).r
end w837530.w092640
