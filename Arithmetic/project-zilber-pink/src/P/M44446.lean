import P.M06183
import P.M93920

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.v129527
open Matrix Complex MvPolynomial w581521 w581521.w063846 w581521.H w581521.H.w638885 w581521.H.w068517 w581521.w964983 w581521.w964983.P w693945
open w581521.w624951 hiding w123946
open w581521.w624951.w800264 (v362421 v599491 w766167 v347674)
open w399838.H (Le)
open w810138.w250134 (w059768)
open scoped IntermediateField

theorem w497575 {K : Type} [CommRing K] {R R' : ℕ} {z : K} (h : w399838.w123946 R z) (e : R ≤ R') : w399838.w123946 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans e, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 e), a.2.2.2⟩
theorem w531632 {α : Type} [v405338 ℂ α] {R R' : ℕ} {S : α → Prop} (e : R ≤ R') (h : w671894 R S) : w671894 R' S := fun w a w' a' q =>
  h w a w' a' fun P Q p p' => q P Q ⟨p.1.trans e, fun m => w497575 (p.2 m) e⟩ ⟨p'.1.trans e, fun m => w497575 (p'.2 m) e⟩
theorem w134669 {D : w063846} {R R' : ℕ} (h : w224615 D R) (e : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => w497575 (h.2.2 i) e⟩
theorem w738555 {D : w063846} {R R' : ℕ} {y : w295602 D.n ℝ} (h : w561525.w145145 D R y) (e : R ≤ R') : w561525.w145145 D R' y := ⟨h.1, fun i => w497575 (h.2 i) e⟩
theorem w245106 {R R' : ℕ} (e : R ≤ R') : w871030 R ≤ w871030 R' := IntermediateField.adjoin.mono _ _ _ fun _ h => w497575 h e
theorem w857532 {n : ℕ} {K K' : w870640} {q : ℕ} {α g : w427199 n ℚ} (h : v593690 K q α g) (e : K ≤ K') : v593690 K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem w024579 {F : ℕ → ℕ} (g : w265480 F) (i : ℕ) : ∀ x, w399838.A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← w400815]; exact (g.le _).trans (g.mono (h x))
theorem w841207 (j : ℕ) : Monotone (w399838.A j) := (ack_mono_right 6).iterate j
theorem w878909 {F : ℕ → ℕ} (g : w265480 F) (R a : ℕ) (h : a ≤ w399838.A 325 (F (w399838.A 80 (w399838.A 60 R)))) : a ≤ w733626 F R := by
  have w281353 : id ≤ F := fun x => (v381367 le_rfl).trans (g.le x)
  have h1 : w399838.A 80 (w399838.A 60 R) ≤ F^[16] R :=
    (w400815 (j := 80) (k := 60) (R := R)).trans_le ((w743159 (by decide : 80 + 60 ≤ 9 * 16)).trans (w024579 g 16 R))
  have h2 : F (w399838.A 80 (w399838.A 60 R)) ≤ F^[17] R := (g.mono h1).trans_eq (Function.iterate_succ_apply' F 16 R).symm
  calc a ≤ w399838.A 325 (F (w399838.A 80 (w399838.A 60 R))) := h
    _ ≤ w399838.A (9 * 37) (F^[17] R) := (w743159 (by decide)).trans (w841207 _ h2)
    _ ≤ F^[37] (F^[17] R) := w024579 g 37 _
    _ = F^[54] R := (Function.iterate_add_apply F 37 17 R).symm
    _ ≤ F^[99] R := Function.monotone_iterate_of_id_le w281353 (by decide : 54 ≤ 99) R
theorem w595492 {Z c1 q n : ℕ} (w749787 : 2 ≤ Z) (h : q ≤ Z ^ c1) : (3 * q ^ 3) ^ n ≤ Z ^ ((3 * c1 + 2) * n) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ n
  have : 4 ≤ Z ^ 2 := by nlinarith
  calc 3 * q ^ 3 ≤ Z ^ 2 * (Z ^ c1) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 3)
    _ = Z ^ (3 * c1 + 2) := by ring
theorem w529752 {Z c1 q c0 : ℕ} (w749787 : 2 ≤ Z) (h : q ≤ Z ^ c1) : (q + 2) ^ c0 ≤ Z ^ ((c1 + 2) * c0) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c0
  have h1 : 1 ≤ Z ^ c1 := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ Z ^ 2 := by nlinarith
  have := Nat.mul_le_mul_left (Z ^ c1) h4
  calc q + 2 ≤ Z ^ c1 * Z ^ 2 := by linarith
    _ = Z ^ (c1 + 2) := (pow_add ..).symm

theorem w905717 (kf : w399838.w624951.w225665) (core : w399838.w624951.w811879) (w066701 : w399838.w624951.w033972) (w942977 : w399838.w624951.w562011) (w750059 : w399838.w624951.w933428)
    (lv : w581521.F.w249175) (cn : w581521.w964983.w731612) (m0 : w581521.w234091.v132643) (pc : w581521.w234091.w516496) (hk : w581521.w234091.w678707) (cos : w581521.w624951.w865193) (w783540 : w581521.w624951.w510712)
    (w501155 : w581521.w624951.w919173) (w221899 : w581521.w624951.w989057) (sep : w581521.w624951.w973852) : w399838.w624951.w481345 := by
  intro F w983202 D C R ⟨sd, gen, w880042, w685942, c, k, z, y, w, sz, w619114, cm, w978985⟩
  have B : w524132 R := sd.1
  obtain ⟨-, -, -, ζ, w322035, w748856, w112077⟩ := kf R B
  have w882505 : w182391 C ζ := ⟨w748856, by rw [w112077]; exact IntermediateField.subset_adjoin ℚ _ w880042⟩
  have G := w942977 D C c k w R z ζ w619114 w882505 w112077.ge
  obtain ⟨N₀, hN, Δ, w314287, core⟩ := core D R y cm.1.1 sd gen cm.2
  have e1 : R ≤ w399838.A 60 R := v381367 le_rfl
  obtain ⟨α, ⟨q₀, hq₀, w330225, dα⟩, w719518, w674485, c1, hc1, w066701⟩ := w066701 D (w399838.A 60 R) y N₀ (w134669 sd e1) (w738555 cm e1) w314287 hN
  have e2 : w399838.A 80 (w399838.A 60 R) ≤ F (w399838.A 80 (w399838.A 60 R)) := (v381367 le_rfl).trans (w983202.le _)
  have w316332 : R ≤ F (w399838.A 80 (w399838.A 60 R)) := (v381367 (v381367 le_rfl)).trans e2
  have ke : w871030 (w399838.A 60 R) ≤ w871030 (F (w399838.A 80 (w399838.A 60 R))) := w245106 ((v381367 le_rfl).trans e2)
  have w399938 : w094256 C c k (F (w399838.A 80 (w399838.A 60 R))) ζ z y α :=
    ⟨⟨w134669 sd w316332, w738555 cm w316332, fun i j => w497575 (w719518 i j) e2, sz.trans w316332⟩,
      ⟨G, w619114.1, fun I => (w619114.2 I).imp fun _ h => ⟨h.1, fun ν => w497575 (h.2.1 ν) w316332, h.2.2⟩⟩, w674485,
      w978985 _ (v381367 (v381367 le_rfl)) q₀ hq₀ α w330225 dα w719518⟩
  obtain ⟨c0, hc0, w750059⟩ := w750059 D C c k w _ ζ z y α w399938 (w531632 w316332 w685942)
  have w528889 : w524132 (F (w399838.A 80 (w399838.A 60 R))) := (w134669 sd w316332).1
  have w456038 : c1 ≤ w399838.A 320 (F (w399838.A 80 (w399838.A 60 R))) := v381367 (hc1.trans e2)
  have w292208 : D.n ≤ w399838.A 320 (F (w399838.A 80 (w399838.A 60 R))) := v381367 (sd.2.1.1.trans w316332)
  have t1 : 3 * c1 + 2 ≤ w399838.A 322 (F (w399838.A 80 (w399838.A 60 R))) := ad w528889 (v665522 w528889 (w220534 w528889 (by decide)) w456038) (w220534 w528889 (by decide))
  have t2 : D.n ^ 2 ≤ w399838.A 321 (F (w399838.A 80 (w399838.A 60 R))) := w857491 w528889 w292208 (w220534 w528889 (by decide))
  have w823203 : (3 * c1 + 2) * D.n ^ 2 ≤ w399838.A 323 (F (w399838.A 80 (w399838.A 60 R))) := v665522 w528889 t1 (up t2)
  have w748634 : (c1 + 2) * c0 ≤ w399838.A 322 (F (w399838.A 80 (w399838.A 60 R))) := v665522 w528889 (ad w528889 w456038 (w220534 w528889 (by decide))) (up hc0)
  have w874698 : (3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1 ≤ w399838.A 325 (F (w399838.A 80 (w399838.A 60 R))) :=
    ad w528889 (ad w528889 w823203 (up w748634)) (up w456038)
  have w151872 : Fintype.card (w529675 C c) = C.r 3 ^ (c.N + 1) * ((c.N + 1) * C.r 3) := by simp [w529675]
  have m1 : Fintype.card (w529675 C c) ≤ w399838.A 3 R := by
    have r1 : C.r 3 ≤ w399838.A 1 R := v381367 (by omega)
    have n1 : c.N + 1 ≤ w399838.A 1 R := ad B (v381367 (by omega)) (w220534 B (by decide))
    rw [w151872]; exact v665522 B (w857491 B r1 n1) (up (v665522 B n1 r1))
  refine ⟨ζ, w497575 w322035 (w878909 w983202 R _ ((w841207 1 w316332).trans (w743159 (by decide)))), w882505, Fintype.card (w529675 C c),
    w878909 w983202 R _ (m1.trans ((w841207 3 w316332).trans (w743159 (by decide)))), _, w878909 w983202 R _ w874698, fun Z N w749787 n0 w971215 => ?_⟩
  obtain ⟨l, q, O, lp, w447730, w900349, lq, q0, w764055, w161593, w753680, fl⟩ := w066701 Z N w749787 n0 w971215
  obtain ⟨r, p, w575353, p1, p2, w042049⟩ := w750059 q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  have w970999 : 1 ≤ Z := by omega
  have w747348 : (3 * q ^ 3) ^ D.n ^ 2 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (w595492 w749787 w764055).trans (Nat.pow_le_pow_right w970999 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have w583709 : (q + 2) ^ c0 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (w529752 w749787 w764055).trans (Nat.pow_le_pow_right w970999 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have w462446 : l ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (Nat.le_of_dvd q0 lq).trans (w764055.trans (Nat.pow_le_pow_right w970999 (Nat.le_add_left c1 _)))
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have w589363 : ∀ γ ∈ D.w499190 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (v089970 γ x) i = D.w825404 (v930430 D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have w456755 : ∀ α, D.v463352 D α → ∀ γ ∈ D.w499190 3, ∀ a, ∀ x ∈ D.X, r * (z * w128421 C c k α a (v089970 γ x)) =
      (D.w825404 (v930430 D γ) x ^ k) ^ j * (r * (z * w128421 C c k (α * w430843 γ) a x)) := fun α i γ g a x b => by
    have := (w733844 cn (aut γ g) b).1
    rw [((w221899 D C c k w α i a).2 γ g x b).2, w964983.v276258, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (w427199 D.n ℚ), ∀ α, α ∈ 𝒜 ↔ w387423 D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (w059768 (C.θ 3 x)) (r * (z * w128421 C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have w322672 : ∀ α ∈ 𝒜, ∀ γ ∈ D.w499190 3, α * w430843 γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (w893910 (aut γ g) b)
    rw [w456755 α ((h𝒜 α).1 h).1.1.1 γ g a x b, v362421 p2 (w589363 γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (w733844 cn (aut γ g) b).1))⟩
  refine ⟨l, lp, w447730, w462446, w900349, w501155 D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * w128421 C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, w747348⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (w902096 D).smul_mem ((w902096 D).smul_mem
      (w221899 D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨w322672 α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, w933133.w259692 p1 w583709, fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((w221899 D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [w456755 α ((h𝒜 α).1 h).1.1.1 γ g _ x b, w589363 γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (w902996 G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, w265582, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, w387164, w136914⟩, -, -, w807418⟩ := m0 D (w234091.w964141 C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨w783540 D C σ _ _ u _ _ v α β q mk mk' w265582 i d, fun a t b => ?_⟩, ⟨_, _, v, mk', w265582⟩, fun i a => ?_⟩
    · have w654583 := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (w234091.w964141 C).tot (3 * M) _ _ _ u' w654583 (dvd_mul_right _ _) w387164 t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((w807418 _ _ _ w654583 (dvd_mul_right _ _) ((w136914 _ w654583 _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (w059768 (C.θ 3 t')) = w059768 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (w214489 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, v362421 p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, v362421 p2 (t := C.θ 3 x) (t' := w810138.F.v343061 (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [w575353.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := v599491 lp w161593
  have w652651 := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v w753680 (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) w652651)) (fun a i j => (lt _).2 (w652651.trans (b a i j)))
    (fun a h i => (lt _).2 (w652651.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, ⟨g2, w988487⟩, w731638⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (w322672 g ((h𝒜 g).2 ⟨g1, w042049 g g1 ⟨g2, w857532 w988487 ke⟩⟩) _ (inv_mem δ.2))
  have w476996 : ∀ γ, (v930430 D γ).map σ = v930430 D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [w766167 cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, w476996, w476996]
  exact v347674 ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs w731638 i j

end w399838.w624951.v129527
