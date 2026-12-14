import P.M34963
import P.M37183
import P.M07810
import P.M84747
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w581521.LT.A w380013 Complex
open w692049 (w555103)
open v011509 (v157470 w150603)
open w933418 (v083616 v159054)
variable {n N m l l₀ : ℕ} {L : w148367 n} {L' : w148367 N} {L'' : w148367 m} {Q : Matrix (Fin N) (Fin n) ℂ}

theorem w733864 {c : ℂ} (h : ∀ σ : w509195, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := w581521.w240050.w769822.w223935 (w810138.F.w774639 w810138.F.w094303) h
variable (L L' Q) in
def w779333 : Prop := ∀ x y, Q *ᵥ B L x y = B L' (Q *ᵥ x) (Q *ᵥ y)
theorem w842970 : w779333 L L' Q ↔ ∀ x, Q * ad L ℂ x = ad L' ℂ (Q *ᵥ x) * Q := forall_congr' fun x =>
  (ext_iff_mulVec.trans (forall_congr' fun y => by rw [w532108, w532108, mulVec_mulVec, mulVec_mulVec])).symm
theorem w779333.mul {Q' : Matrix (Fin m) (Fin N) ℂ} (a : w779333 L' L'' Q') (b : w779333 L L' Q) : w779333 L L'' (Q' * Q) := fun x y => by
  rw [← mulVec_mulVec, b, a, mulVec_mulVec, mulVec_mulVec]
theorem w779333.map (a : w779333 L L' Q) (σ : w509195) : w779333 L L' (Q.map σ) := fun x y => by
  rw [← w233855 σ x, ← w233855 σ y, ← w474321, ← w768181, ← w768181, ← w768181, a, w474321]
theorem w779333.v308409 {L' : w148367 n} {P P' : w427199 n ℂ} (a : w779333 L L' P) (e : P * P' = 1) : w779333 L' L P' := fun x y => by
  rw [← one_mulVec (B L _ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a, mulVec_mulVec x, mulVec_mulVec y, e, one_mulVec, one_mulVec]
theorem w942573 {H : w555103 N l} {x} (σ : w509195) (h : x ∈ w757551 H) : S σ x ∈ w757551 H := fun i f => (congrArg σ (h i f)).trans (map_zero σ)
theorem w125289.map {H : w555103 N l} {H₀ : w555103 n l₀} (q : w125289 H H₀ Q) (σ : w509195) : w125289 H H₀ (Q.map σ) :=
  ⟨q.σ, q.σ₀, w842970.1 (w779333.map q.w059037 σ), fun v => let ⟨w, e⟩ := q.w020667 (S σ.symm v); ⟨S σ w, by rw [← w768181, e, w233855]⟩,
    fun x h => by rw [← w233855 σ x, ← w768181]; exact w942573 σ (q.w133764 _ (w942573 _ h))⟩
theorem w688233.map {π} (h : w688233 L π) (σ : w509195) : w688233 L (π.map σ) := fun x => ext_iff_mulVec.2 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← w532108, ← w532108, ← w233855 σ x, ← w233855 σ y, ← w474321, ← w768181, ← w768181, h.r, w474321]
theorem w688233.w391106 {π P P' : w427199 n ℂ} {L' : w148367 n} (h : w688233 L π) (a : w779333 L L' P) (e : P * P' = 1) : w688233 L' (P * π * P') :=
  fun x => ext_iff_mulVec.2 fun y => by
    simp only [← mulVec_mulVec, ← w532108]
    rw [a.v308409 e, h.r, a, mulVec_mulVec x, e, one_mulVec]
theorem w551679 : w405741 := fun D C g => by
  obtain ⟨σ, u, -, hm, c⟩ := g.w763651
  have e := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)
  rw [M.w156161] at c
  have k : ∀ x, g.P₀ *ᵥ x ∈ v015092 g.𝔱 ↔ x ∈ w757551 g.H₀ := fun x => ⟨fun a => w606223 σ fun h b => mulVec_injective_of_isUnit u (by
    rw [w842970.2 hm, M.w261691 g.w641148 _ (c h b) _ a, mulVec_zero]), c x⟩
  refine ⟨g.w641148, σ, u, hm, k, fun τ => ⟨σ, σ, w842970.1 (((w842970.2 hm).v308409 e).mul ((w842970.2 hm).map τ)), mulVec_surjective_iff_isUnit.2
    ((IsUnit.of_mul_eq_one_right _ e).mul (u.map τ.toRingHom.mapMatrix)), fun x a => (k _).1 ?_⟩⟩
  rw [mulVec_mulVec, ← mul_assoc, e, one_mul, ← w233855 τ x, ← w768181]
  exact M.w981416 τ (c _ (w942573 _ a))

variable {D : w063846} {s : w380013.w681938} {y y' : w295602 D.n ℝ} {E : Matrix (Fin s.s.N) (Fin D.n) ℂ} {g : w427199 s.s.N ℂ}
variable (s y E) in
structure w196953 : Prop where
  w020667 : Function.Surjective E.mulVec
  lm : w779333 D.L s.H.L E
  ker : ∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.w046811 y' *ᵥ x = 0
  rk : (E * D.v132842 y).rank = s.s.m
  up : ∀ x, E *ᵥ D.v132842 y *ᵥ x ∈ w617979 s.H ℂ (w912200 s.μ) ∧ E *ᵥ (1 - D.pm y) *ᵥ x ∈ w617979 s.H ℂ (w912200 (-s.μ))ᶜ
theorem w826993 : w933418.Frame s.s y E ↔ w196953 s y E := by
  have r : E.rank = s.s.N ↔ Function.Surjective E.mulVec :=
    ⟨fun h => LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (by simp))),
      fun h => by rw [Matrix.rank, LinearMap.range_eq_top.2 h]; simp⟩
  have v : ∀ (A : w427199 D.n ℂ) a, E a ᵥ* A = 0 ↔ ∀ x, (E *ᵥ A *ᵥ x) a = 0 := fun A a =>
    dotProduct_eq_zero_iff.symm.trans (forall_congr' fun x => by rw [← dotProduct_mulVec]; rfl)
  have w247127 : ∀ a, s.s.w a ≠ 2 ↔ s.H.wt a ∉ w912200 s.μ := fun a => by
    have := s.hH.2.2 a; have := (s.s.w a).2
    simp only [w912200, Set.mem_setOf_eq, Ne, Fin.ext_iff]; omega
  have w187560 : ∀ a, s.s.w a = 0 ↔ s.H.wt a ∉ (w912200 (-s.μ))ᶜ := fun a => by
    have := s.hH.2.2 a
    simp only [w912200, Set.mem_compl_iff, Set.mem_setOf_eq, Fin.ext_iff, dotProduct_neg]; omega
  have w850106 : ∀ a, E a ᵥ* D.pm y = E a ↔ E a ᵥ* (1 - D.pm y) = 0 := fun a => by rw [vecMul_sub, vecMul_one, sub_eq_zero, eq_comm]
  simp only [w933418.Frame, r, ← s.hH.2.1, ← w842970, w247127, w187560, w850106, v]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => ⟨fun i f => (e i).1 f x, fun i f => (e i).2 f x⟩⟩,
    fun f => ⟨f.1, f.2, f.3, f.4, fun i => ⟨fun a x => (f.5 x).1 i a, fun a x => (f.5 x).2 i a⟩⟩⟩
theorem w196953.mul (f : w196953 s y E) (a : Lie.v298013 s.H.L g) (r : (g * E * D.v132842 y').rank = s.s.m)
    (u : ∀ x, (g * E) *ᵥ D.v132842 y' *ᵥ x ∈ w617979 s.H ℂ (w912200 s.μ) ∧ (g * E) *ᵥ (1 - D.pm y') *ᵥ x ∈ w617979 s.H ℂ (w912200 (-s.μ))ᶜ) : w196953 s y' (g * E) :=
  ⟨fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := f.w020667 w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩, (w842970.2 a.2).mul f.lm, fun x => by
      rw [← f.ker, ← mulVec_mulVec, (mulVec_injective_of_isUnit a.1).eq_iff' (mulVec_zero _)], r, u⟩
theorem w196953.w391106 (f : w196953 s y E) (a : Lie.v298013 s.H.L g) {G G' : w427199 D.n ℂ} (b : w581521.L.w954675 D.L G) (e : G * G' = 1) (c : v337716 y' = G *ᵥ v337716 y)
    (k : g * E = E * G') : w196953 s y' (g * E) := by
  have t : G' * D.w046811 y' = D.w046811 y * G' := by rw [w063846.w046811, b.v308409 e, c, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; rfl
  have t2 : G' * D.w046811 y' ^ 2 = D.w046811 y ^ 2 * G' := SemiconjBy.pow_right t 2
  have p1 : G' * D.v132842 y' = D.v132842 y * G' := by simp [w063846.v132842, mul_add, add_mul, t, t2]
  have p2 : G' * (1 - D.pm y') = (1 - D.pm y) * G' := by simp [w063846.pm, mul_sub, sub_mul, t, t2]
  refine f.mul a (by
    rw [k, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse e), f.rk]) fun x => ?_
  rw [k, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x G', mulVec_mulVec x G', p1, p2, ← mulVec_mulVec, ← mulVec_mulVec]
  exact f.up _
theorem w045181 {H : w555103 N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (f : w779333 D.L H.L E) {z} (e : E *ᵥ (-I • v337716 y) = z) (c : z ∈ w757551 H) (x a) :
    (E *ᵥ D.v132842 y *ᵥ x) a = (v599770 H a z + v599770 H a z ^ 2) / 2 * (E *ᵥ x) a ∧
      (E *ᵥ (1 - D.pm y) *ᵥ x) a = (2 + v599770 H a z - v599770 H a z ^ 2) / 2 * (E *ᵥ x) a := by
  have k : ∀ x, (E *ᵥ D.w046811 y *ᵥ x) a = I * v599770 H a z * (E *ᵥ x) a := fun x => by
    rw [mul_assoc, ← w002704 c, ← e, ← f, map_smul, LinearMap.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    simp [w532108, w063846.w046811]
  simp only [w063846.v132842, w063846.pm, sq, neg_mulVec, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, one_mulVec, mulVec_neg, mulVec_sub,
    mulVec_add, mulVec_smul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
  exact ⟨by linear_combination (-(v599770 H a z + v599770 H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I,
    by linear_combination (-(v599770 H a z - v599770 H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I⟩
theorem w196953.co (f : w196953 s y E) (c : E *ᵥ (-I • v337716 y) ∈ w757551 s.H) : v405338 s.H s.μ (E *ᵥ (-I • v337716 y)) := by
  generalize e : E *ᵥ (-I • v337716 y) = z at *
  have k : ∀ a, (s.H.wt a ⬝ᵥ s.μ ≤ 0 → v599770 s.H a z + v599770 s.H a z ^ 2 = 0) ∧ (s.H.wt a ⬝ᵥ s.μ < 0 → v599770 s.H a z = -1) := fun a => by
    obtain ⟨x, u⟩ := f.w020667 (w779527 a)
    obtain ⟨p1, p2⟩ := w045181 f.lm e c x a
    rw [u, show w779527 a a = 1 from Pi.single_eq_same _ _] at p1 p2
    have : s.H.wt a ⬝ᵥ s.μ ≤ 0 → v599770 s.H a z + v599770 s.H a z ^ 2 = 0 := fun b => by linear_combination 2 * (f.up x).1 a b.not_gt - 2 * p1
    exact ⟨this, fun b => by linear_combination (f.up x).2 a (not_not.2 (o097893.not_right.2 b.not_ge)) - p2 + this b.le / 2⟩
  refine ⟨c, fun a => ?_⟩
  obtain ⟨b, u⟩ := v011509.w224517 s.hH.1 a
  have v := k b
  rw [v011509.w964868 u, w721448 s.hH.1 c u] at v
  have := s.hH.2.2 a
  have := (s.s.w a).2
  rcases lt_trichotomy (s.H.wt a ⬝ᵥ s.μ) 0 with t | t | t
  · rw [(k a).2 t, show s.H.wt a ⬝ᵥ s.μ = -1 by omega]; simp
  · rw [t, Int.cast_zero]; linear_combination (k a).1 t.le / 2 - v.1 (by omega) / 2
  · rw [show s.H.wt a ⬝ᵥ s.μ = 1 by omega, Int.cast_one]; linear_combination -v.2 (by omega)

variable {𝔱 : w508236 D.n} {H₀ : w555103 D.n l₀} {P : w427199 D.n ℂ}
namespace w558391
variable (d : w558391 D 𝔱 H₀ P)
include d
theorem r : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 d.un)
theorem w384715 : P⁻¹ * P = 1 := mul_eq_one_comm.1 d.r
theorem w830936 (x) : P *ᵥ P⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, d.r, one_mulVec]
theorem v836415 (x) : P⁻¹ *ᵥ P *ᵥ x = x := by rw [mulVec_mulVec, d.w384715, one_mulVec]
theorem v858588 : w779333 H₀.L D.L P := w842970.2 d.hm
theorem w032096 {x} (h : x ∈ v015092 𝔱) : P⁻¹ *ᵥ x ∈ w757551 H₀ := (d.w133764 _).1 ((d.w830936 x).symm ▸ h)
theorem w253539 (c : ℂ) : c • v337716 D.y₀ ∈ v015092 𝔱 := Submodule.smul_mem _ _ (M.w318149 d.w641148.1.2.2)
theorem w020667 (f : w196953 s y E) : Function.Surjective (E * P).mulVec := fun v =>
  let ⟨w, e⟩ := f.w020667 v; ⟨P⁻¹ *ᵥ w, by rw [← mulVec_mulVec, d.w830936, e]⟩
theorem w927492 (f : w196953 s y E) (c : ∀ a ∈ 𝔱, w111766 s.H (E *ᵥ v337716 (w729349 a))) : w125289 s.H H₀ (E * P) :=
  ⟨s.hH.1, d.σ, w842970.1 (f.lm.mul d.v858588), d.w020667 f, fun x a => mulVec_mulVec x E P ▸
    M.w121806 (W := (w757551 s.H).comap E.mulVecLin) (fun t b => LT.w962482 t ▸ c t b) ((d.w133764 x).2 a)⟩
theorem w092300 {H : w555103 N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (q : w125289 H H₀ (E * P)) {x} (h : x ∈ v015092 𝔱) : E *ᵥ x ∈ w757551 H := by
  rw [← d.w830936 x, mulVec_mulVec]; exact q.w133764 _ (d.w032096 h)
theorem w086941 (nil : w968118) (f : w196953 s D.y₀ E) {b : Fin s.l → _} (hb : ∀ k, s.H.wt (b k) = Pi.single k 1) : ∃ g ∈ G s.H ⊤ (⊤ : Subring ℂ),
    w196953 s D.y₀ (g * E) ∧ w125289 s.H H₀ (g * E * P) ∧ ∃ t : Fin s.l → _, ∀ k, (g * E * P) (b k) (t k) = 1 := by
  have σ := s.hH.1
  have γ := (w507285 σ).1
  obtain ⟨k, w456038, q⟩ := w827912 nil σ d.σ (w842970.1 (f.lm.mul d.v858588)) (d.w020667 f)
  rw [← Matrix.mul_assoc] at q
  have c := d.w092300 q (d.w253539 (-I))
  have lm := (w842970.2 (γ.w667625 w456038).2).mul f.lm
  have w592866 : ∀ v, ∃ x, (k * E) *ᵥ x = v := fun v => let ⟨x, e⟩ := q.w020667 v; ⟨P *ᵥ x, (mulVec_mulVec _ _ _).trans e⟩
  have p := w045181 lm rfl c
  have w915672 : ∀ a, v599770 s.H a ((k * E) *ᵥ (-I • v337716 D.y₀)) ∈ ({0, 1, -1} : Set ℂ) := fun a => by
    obtain ⟨x, e⟩ := w592866 (w779527 a)
    obtain ⟨m, u, v⟩ := LT.w648953 D.mem (x := P *ᵥ w779527 (q.row a).choose) (fun z => w243598 (by rw [← d.v836415 (w779527 _), z, mulVec_zero])) (by
      rw [← d.w830936 (v337716 _), ← w532108, ← d.v858588, w440546 (d.w032096 (M.w318149 d.w641148.1.2.2)), mulVec_smul])
    rw [← d.w830936 (-I • _), mulVec_mulVec, ← q.w536605 (d.w032096 (d.w253539 _)) (q.row a).choose_spec, mulVec_smul, map_smul, v, smul_eq_mul, ← mul_assoc]
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by rw [abs_le] at u; omega
    all_goals simp
  generalize (k * E) *ᵥ (-I • v337716 D.y₀) = z at *
  obtain ⟨ν, v⟩ := w925706 σ c fun a => by
    rcases w915672 a with t | t | t
    exacts [⟨0, by simpa using t⟩, ⟨1, by simpa using t⟩, ⟨-1, by simpa using t⟩]
  replace w915672 : ∀ a, s.H.wt a ⬝ᵥ ν = 0 ∨ s.H.wt a ⬝ᵥ ν = 1 ∨ s.H.wt a ⬝ᵥ ν = -1 := fun a => by
    have := w915672 a
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact_mod_cast this
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine s.μ
  obtain ⟨ρ', w080042, w773159, -⟩ := σ.refine ν
  obtain ⟨k', w475049, e⟩ := v011509.w086024 γ.tow161820 w456038
  obtain ⟨u, u1, w, ⟨w247127, ω, w187560, -⟩, u', w780697, rfl⟩ := γ.w530282 (fun a b _ => r1 a b) (fun a b _ => w080042 a b) w475049
  obtain ⟨x, x1, e1⟩ := v011509.w340419 γ.tow161820 u1
  obtain ⟨x', w838305, e2⟩ := v011509.w340419 γ.tow161820 w780697
  have w223984 := w679883 (γ.w387128 (C := w915899 s.μ) (fun a _ b => r2 a b.2) x1).2
  have y2 := w679883 (γ.w387128 (C := w915899 ν) (fun a _ b => w773159 a b.2) w838305).2
  have key : ∀ a b, x' *ᵥ (k * E) *ᵥ a = (k * E) *ᵥ b → (w * k * E) *ᵥ a = x *ᵥ E *ᵥ b := fun a b t => by
    rw [← one_mulVec (E *ᵥ b), ← mul_eq_one_comm.1 e, ← mulVec_mulVec _ _ k, mulVec_mulVec b, ← t, mulVec_mulVec _ _ x', mul_assoc _ u', e2,
      mul_one, mulVec_mulVec _ x, ← mul_assoc, mul_eq_one_comm.1 e1, one_mul, mulVec_mulVec, Matrix.mul_assoc]
  have a1 := γ.w667625 (mul_mem w247127 w456038)
  have f1 : w196953 s D.y₀ (w * k * E) := f.mul a1 (by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a1.1), f.rk]) fun a => by
      obtain ⟨b, t⟩ := w592866 (x' *ᵥ (k * E) *ᵥ D.v132842 D.y₀ *ᵥ a)
      obtain ⟨b', t'⟩ := w592866 (x' *ᵥ (k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a)
      have m := y2.1 ((k * E) *ᵥ D.v132842 D.y₀ *ᵥ a) fun i j => by
        rcases w915672 i with o | o | o <;> simp [(p a i).1, v, o, w912200] at j ⊢
      have m' := y2.2 ((k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a) fun i j => by
        rcases w915672 i with o | o | o <;> simp [o, w912200] at j
        norm_num [(p a i).2, v, o]
      rw [key _ (D.v132842 D.y₀ *ᵥ b) (funext fun i => by
          have := m i
          rw [(p b i).1, t]
          rcases w915672 i with o | o | o <;> simp_all only [w912200, Set.mem_setOf_eq] <;> norm_num at this ⊢ <;> exact this),
        key _ ((1 - D.pm D.y₀) *ᵥ b') (funext fun i => by
          have := m' i
          rw [(p b' i).2, t']
          rcases w915672 i with o | o | o <;> simp_all only [w912200, Set.mem_setOf_eq, Set.mem_compl_iff, dotProduct_neg] <;> norm_num at this ⊢ <;>
            exact this)]
      exact ⟨w223984.1 _ (f.up b).1, w223984.2 _ (f.up b').2⟩
  have w087246 := q.mul (γ.w667625 w247127) (w992252.2 fun a b i j => w187560 a b fun o => i (by rw [o, show s.H.wt b = 0 from j, map_zero]; rfl))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at w087246
  choose t ht using w087246.row
  obtain ⟨v', w573381⟩ : ∃ v : Fin s.l → ℂˣ, ∀ j, v j * (w * k * E * P) (b j) (t (b j)) = 1 :=
    ⟨fun j => (Units.mk0 _ (ht (b j)))⁻¹, fun j => inv_mul_cancel₀ (ht (b j))⟩
  have t1 := v011509.w954821 (H := s.H) v'
  have a2 := γ.w667625 (w202949 (Λ := ⊤) t1)
  have w374330 : ∀ T, w150603 s.H v' ∈ w646443 s.H ℂ T := fun T => w992252.2 fun a b i j =>
    diagonal_apply_ne _ fun o => i (o ▸ j)
  refine ⟨_, mul_mem (w202949 t1) (mul_mem w247127 w456038), ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ P]
  refine ⟨f1.mul a2 (by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a2.1), f1.rk]) fun a => ?_,
    w087246.mul a2 (w374330 _), t ∘ b, fun j => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec _ (w150603 _ _)]
    exact ⟨w374330 _ _ (f1.up a).1, w374330 _ _ (f1.up a).2⟩
  · rw [w150603, diagonal_mul, hb, v011509.w408466]
    exact w573381 j
theorem tor {g g' : w427199 D.n ℂ} (a : w779333 D.L D.L g) (e : g * g' = 1) (f : ∀ x ∈ v015092 𝔱, g *ᵥ x = x) : ∃ u, g * P = P * w150603 H₀ u := by
  have h := w842970.1 ((d.v858588.v308409 d.r).mul (a.mul d.v858588))
  obtain ⟨y, m, -, r⟩ := v675756 d.σ
  obtain ⟨u, -, k⟩ := v011509.w468405.1 ((w507285 d.σ).2.tor (A := ⊤) h (g' := P⁻¹ * (g' * P)) (by
    rw [mul_assoc, mul_assoc, ← mul_assoc P, d.r, one_mul, ← mul_assoc g, e, one_mul, d.w384715]) (fun i j z => by_contra fun o => z
      (sub_eq_zero.2 (r _ _ ((w748279 (d₀ := (v599770 H₀ · y)) (d := (v599770 H₀ · y))).1 (by
        rw [← w654254 m, h, ← mulVec_mulVec, ← mulVec_mulVec, f _ ((d.w133764 y).2 m), d.v836415]) i j o).symm))) fun _ => trivial)
  exact ⟨u, by rw [← k, ← mul_assoc, d.r, one_mul]⟩
end w558391

end w581521.w556393.w786757
