import P.M82696
import P.M22433
import P.M71544
import P.M25579

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w624951.w207268
open Matrix MvPolynomial w581521 w581521.w063846 w399838.K
open w581521.H (v481252)
open w581521.w624951 (w456816 v083616 w387423)
open w581521.w624951.P (w011665 w028910 w666471 w640331 w542547 w854350 w233756)
open w581521.Z.v080436 (w935529 w358394 w728312 w751940 w287438 w846888 w886663 w823828 w863114)
open w581521.w234091.Ab (w995273)
open w399838.w561525 (w119390 w145145 w806956 Val w309431 w963061 w429721 w599283 w892406 w203318 w933837)
variable {D : w063846} {α : w427199 D.n ℚ} {q k n r M Z : ℕ} {f : w295602 D.n ℝ → ℂ} {θ g : w295602 D.n ℝ → Fin r → ℂ} {y : w295602 D.n ℝ} {F : ℕ → ℕ} {S : w911996}
  (lv : w581521.F.w249175) (it : v568754.w299484) (cn : w964983.w731612) (sl : w234091.SL)

theorem w382937 {κ : Type} [Fintype κ] (i₀ : κ) (x : κ → ℂ) : ∃ i, ‖x‖ ≤ ‖x i‖ :=
  have : Nonempty κ := ⟨i₀⟩
  (Finite.exists_max fun i => ‖x i‖).imp fun _ h => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem w014151 {z : ℚ} (h : w123946 Z z) : w123946 Z (z : ℝ) := h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom z P).trans (by rw [u.2.2.2, map_zero])⟩
def w511031 (θ g : w295602 D.n ℝ → Fin r → ℂ) (n : ℕ) (x : w295602 D.n ℝ) (p : Fin r × Fin r) : ℂ := θ x p.1 ^ n * g x p.2
theorem w692873 (B : w524132 Z) (l : n ≤ Z) (a : w119390 Z (θ y)) (b : w119390 Z (g y)) : w119390 (A 2 Z) (w511031 θ g n y) := by
  obtain ⟨a0, s, s0, a⟩ := a
  obtain ⟨w277002, t, t0, b⟩ := b
  obtain ⟨i, u⟩ := Function.ne_iff.1 a0
  obtain ⟨j, v⟩ := Function.ne_iff.1 w277002
  refine ⟨Function.ne_iff.2 ⟨(i, j), mul_ne_zero (pow_ne_zero n u) v⟩, s ^ n * t, mul_ne_zero (pow_ne_zero n s0) t0, fun p => ?_⟩
  rw [w511031, mul_mul_mul_comm, ← mul_pow]
  exact v104270 B (v644959 B (j := 0) (a p.1) l) (w399838.w624951.v604374 (b p.2))
theorem w397448 (W : v568754.w654877 D 3 θ k) {c : ℝ} (h : ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖g y j‖) : w806956 D ((n + 1) * k) (w511031 θ g n) := by
  refine ⟨Nat.mul_pos n.succ_pos W.1, fun j f m => ?_⟩
  rw [mul_comm _ k, mul_assoc] at m
  obtain ⟨P, p, e⟩ := (W.2 _ f).1 m
  obtain ⟨C, b⟩ := w561525.w337339.hb p
  refine ⟨|C| * |c| ^ j, fun y u => ?_⟩
  obtain ⟨l, v⟩ := h y u
  obtain ⟨i, w⟩ := w382937 l (θ y)
  have t : ‖θ y‖ ^ (n + 1) ≤ |c| * ‖w511031 θ g n y‖ := by
    have := norm_le_pi_norm (w511031 θ g n y) (i, l)
    rw [w511031, norm_mul, norm_pow] at this
    rw [pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w n) v (norm_nonneg _) (by positivity)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left this (abs_nonneg c)))
  rw [e y u, mul_assoc, ← mul_pow]
  refine (b _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) t j
theorem w449559 (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020) (z : w524132 Z) (n : D.n ≤ Z) (h : D.v463352 D α) (s : w599178 Z α) (c : w145145 D Z y) :
    w145145 D (A 1 Z) (v481252 D α y) := by
  obtain ⟨-, -, a, b, -⟩ := w599009 D D _ _ y h (L.w115923 (w924829 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩).2.2.2.2.1)
  exact ⟨((w059456 D).2.1 _ (w640331 h c.1.1)).2 ((congrArg (D.w457948 · _) b).trans (a.trans (((w059456 D).2.1 y c.1.1).1 c.1))),
    w561525.w337339.v481252 z n (fun x => w014151 (s x.1 x.2.1)) c.2⟩
theorem co (G : w265480 F) (nm : w451509 F S) (sd : w224615 D Z) (l : v080436 M Z) (c : w145145 D Z y) : w671894 (F (F Z)) (w767558 D ((S.C D).θ M)) := by
  have z : w343542 (0 : w427199 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.w779923 D D 0 y M M Z sd sd l l (fun _ _ => w060607.w031921 (l.1.trans_le l.2.2)) c.2
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], c.1.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact c.1.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M Z sd l).r
  have B : w524132 (F Z) := sd.1.trans (w963061 G Z)
  generalize (S.C D).θ M = θ at *
  have := v783589.w303121.w975141 B
  have : w219439 (w975141 B) ((S.C D).r M) 0 := ⟨r⟩
  have := (w673381.v376620 (s := w975141 B) d).comp
  have e : w671894 (A 9 (F Z)) fun x : Fin ((S.C D).r M) → ℂ => ∃ a, w547025 D.X θ (fun _ => θ y) (x, a) := w946645 (w975141 B) 9
  have e' : (fun x : Fin ((S.C D).r M) → ℂ => ∃ a, w547025 D.X θ (fun _ => θ y) (x, a)) = w767558 D θ := _root_.funext fun x => propext
    ⟨fun ⟨_, u, m, s, _, a, _, b⟩ => ⟨u, m, s, a, congrArg Prod.fst b⟩,
      fun ⟨u, m, s, a, b⟩ => ⟨_, u, m, s, 1, a, one_ne_zero, Prod.ext b rfl⟩⟩
  rw [e'] at e
  exact w933837 e (G.le _)

include lv it in
theorem w236842 {𝒯} (B : D.Base 3 θ 𝒯) (W : v568754.w654877 D 3 θ k) (p : 0 < M) (m : D.w387038 M k f) : ∃ c : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ c * ‖θ y‖ := by
  have L := w926680.J.w441847 (D := D) lv p
  obtain ⟨P, o, e⟩ := it D 3 _ θ 𝒯 (by decide) dvd_rfl B k 1 _ f m.1 W ⟨L.1, ⟨L.2.1.ne'⟩⟩ fun γ i y u => by
    rw [mul_one]; exact m.2 γ i.1 y u
  refine (w561525.w337339.w744003 o 1).imp fun c h y u => ?_
  have ρ := norm_pos_iff.2 (B.model.ne y u)
  have := h _ (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ρ.ne']) _ (e (‖θ y‖ : ℂ)⁻¹ y u)
  rwa [pow_one, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' ρ] at this
include cn sl
theorem w405389 (h : D.v463352 D α) (a : q • α ∈ w935529 D.n) (a' : q • α⁻¹ ∈ w935529 D.n) (m : D.w387038 3 k f) : D.w387038 (3 * q ^ 2) k (w581521.w624951.v728589 α k f) := by
  obtain ⟨M, -, s⟩ := (sl D α h).1 3 three_pos
  refine ⟨(s k f m).1, fun γ i y u => ?_⟩
  obtain ⟨S, s, e⟩ := w358394 h a a' dvd_rfl (w751940 i)
  obtain ⟨δ, d, e'⟩ := w728312 (w846888 (w846888 h (w287438 i)) (w886663 h)) s e
  have e1 := w011665 cn (α := α) (k := k) (f := f) (w287438 i) u
  have e2 := w011665 cn (α := w430843 δ) (k := k) (f := f) h u
  rw [w028910] at e1 e2
  rw [e', mul_assoc, nonsing_inv_mul _ (w823828 h), mul_one, e1] at e2
  have w694113 : w581521.w624951.v728589 α k (w964983.v276258 D δ k f) y = w581521.w624951.v728589 α k f y := congrArg (· / _) (w666471 cn m d (w640331 h u))
  exact ((div_eq_iff (pow_ne_zero k (w964983.P.w733844 cn (v783488.w851393.w206181 i) u).1)).1 (e2.trans w694113)).trans (mul_comm _ _)
include lv it
theorem low {𝒯} (B : D.Base 3 θ 𝒯) (W : v568754.w654877 D 3 θ k) (h : D.v463352 D α) :
    ∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖w581521.w624951.v728589 α k (θ · j) y‖ := by
  obtain ⟨M, p, s⟩ := (sl D _ (w886663 h)).1 3 three_pos
  choose c hc using fun i => w236842 lv it (f := w581521.w624951.v728589 α⁻¹ k (θ · i)) B W p (s k _ (w854350 W i))
  obtain ⟨C, l⟩ := Finite.exists_le c
  refine ⟨C, fun y u => ?_⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (B.model.ne y u)
  obtain ⟨i, a⟩ := w382937 i₀ (θ y)
  obtain ⟨j, b⟩ := w382937 i₀ (θ (v481252 D α y))
  have e := w011665 cn (α := α⁻¹) (k := k) (f := (θ · i)) h u
  rw [nonsing_inv_mul _ (w823828 h), ← show w430843 (1 : w473129 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, w028910,
    w666471 cn (w854350 W i) (one_mem _) u] at e
  refine ⟨j, a.trans ((congrArg norm e).trans_le ?_)⟩
  change ‖w581521.w624951.v728589 α⁻¹ k (θ · i) (v481252 D α y) / D.w825404 (v083616 α) y ^ k‖ ≤ |C| * ‖θ (v481252 D α y) j / D.w825404 (v083616 α) y ^ k‖
  rw [norm_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hc i _ (w640331 h u)).trans (mul_le_mul ((l i).trans (le_abs_self C)) b (norm_nonneg _) (abs_nonneg C)))
    (norm_nonneg _)

variable (ho : v568754.w444342) (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020) (w130284 : v783488.w832119) (G : w265480 F) (nm : w451509 F S)
include ho w924829 w599009 w059456 G nm
theorem w978985 (w626589 : w463310.w609263 F) (va : w463310.w026662 F S) {B Y : ℕ} (sd : w224615 D B) (W : v568754.w654877 D 3 ((S.C D).θ 3) k) (w456038 : k ≤ B) (r1 : (S.C D).r 3 ≤ B)
    (c : w145145 D B y) (l : q ≤ B) (p : 0 < q) (d : w387423 D q α) (s : w599178 B α) (w369714 : F^[30] B ≤ Y) : w207828 (S.C D) k Y y α := by
  have u := w963061 G
  have up : ∀ j ≤ 30, F^[j] B ≤ Y := fun j e => (w429721 G e B).trans w369714
  have : w219439 (w407511 sd.1) q 0 := ⟨l⟩
  have w234606 : v080436 (3 * q ^ 2) (F B) := ⟨by positivity, dvd_mul_right _ _, w561525.w337339.v191352 G (w294069 sd.1 _)⟩
  have w166225 : v080436 3 B := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have f1 := fun i => w405389 cn sl d.1.1 (w863114 d.1.2) (w863114 d.2.1.2) (w854350 W i)
  generalize 3 * q ^ 2 = M at w234606 f1
  have s1 := w892406 sd (u B)
  have N := nm.nm D M _ s1 w234606
  obtain ⟨k', w475049, bs⟩ := N.bs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero bs.2.1.ne'
  have w583709 := (u B).trans (u _)
  have w462446 := w583709.trans (u _)
  have w643057 : w524132 (F (F B)) := le_trans sd.1 w583709
  have : w219439 (w407511 w643057) n 0 := ⟨n.le_succ.trans w475049⟩
  have : w219439 (w407511 w643057) k 0 := ⟨w456038.trans w583709⟩
  have : w219439 (w407511 w643057) ((S.C D).r M) 0 := ⟨N.r⟩
  have : w219439 (w407511 w643057) ((S.C D).r 3) 0 := ⟨r1.trans w583709⟩
  have sz : n + 1 + (S.C D).r M + k + (S.C D).r 3 * (S.C D).r 3 ≤ F (F (F B)) := w561525.w337339.v191352 G (w294069 w643057 _)
  have w207706 : F ≤ F^[3] := fun x => w429721 G (j := 1) (k := 3) (by decide) x
  have w910977 : Val F D (F B) ((S.C D).θ M) := va D M _ s1 w234606
  have v3 : Val F D B ((S.C D).θ 3) := va D 3 B sd w166225
  have w085608 := fun i => w995273 lv w234606.2.1 (w854350 W i)
  have T : ∀ g : _ → Fin _ → ℂ, (∀ j, D.w387038 M k (g · j)) → (∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖(S.C D).θ 3 y‖ ≤ |c| * ‖g y j‖) →
      (∀ Z ≥ B, ∀ x, w145145 D Z x → w119390 (F (F Z)) (g x)) → ∀ i, w309431 D (w123946 Y) k ((S.C D).θ M) fun x j => w511031 ((S.C D).θ 3) g n x (i, j) := by
    rintro g fg ⟨c, hc⟩ w806244 i
    obtain ⟨t, P, t0, h⟩ := w561525.w337339.w734900 lv (fun D M a b => ⟨_, _, _, ((S.C D).base M a b).1⟩) it ho (w561525.w806650 G (j := 3) (by decide)) D B
      (w561525.w161096.mono w207706 le_rfl (w626589 D B sd).1) _ w462446 M (n + 1) _ _ k _ (w511031 ((S.C D).θ 3) g n) (w561525.w962210 w234606 ((u _).trans (u _))) (by simpa using sz)
      (w561525.w992810 bs) (w561525.Val.mono w207706 ((u _).trans (u _)) w910977)
      (fun p => by rw [add_one_mul]; exact w581521.w234091.Ab.w186267 (w233756 (w085608 p.1) n) (fg p.2)) (w397448 W hc) fun Z z x m =>
        (w692873 (le_trans sd.1 ((w462446.trans z).trans ((u Z).trans (u _)))) ((n.le_succ.trans w475049).trans (G.mono (G.mono (w462446.trans z))))
          ((v3 Z (w462446.trans z) x m).mono (u _)) (w806244 Z (w462446.trans z) x m)).mono ((w599283 (by decide) _).trans (G.le _))
    exact ⟨t, fun j => P (i, j), t0, fun j => ⟨(h _).1, fun m => w203318 ((h _).2.1 m) (up 30 le_rfl), (h (i, j)).2.2⟩⟩
  have b := ((S.C D).base 3 (by decide) dvd_rfl).1
  refine ⟨M, n + 1, w234606.1, w234606.2.1, (w561525.w992810 bs).2, (le_trans (by omega) sz).trans (up 3 (by decide)), f1,
    w933837 (co G nm s1 w234606 (c.mono (u B))) (up 3 (by decide)), (w910977 _ le_rfl y (c.mono (u B))).mono (up 2 (by decide)),
    (v3 B le_rfl y c).mono (up 1 (by decide)), fun i => ⟨T _ w085608 ⟨1, fun y m => ?_⟩ (fun Z z x m => (v3 Z z x m).mono (u _)) i,
      T (fun x j => w581521.w624951.v728589 α k (w456816 (S.C D) j) x) f1 (low lv it cn sl b W d.1.1) (fun Z z x m => ?_) i⟩⟩
  · simpa only [abs_one, one_mul] using w382937 i _
  · have z' := w892406 sd z
    have := w561525.w337339.w408068 (v3 _ (z.trans (u Z)) _ ((w449559 w924829 w599009 w059456 z'.1 z'.2.1.1 d.1.1 (w561525.w412931 s z) m).mono (w561525.w337339.v191352 G le_rfl)))
      (inv_ne_zero (pow_ne_zero k (w542547 cn d.1.1 m.1.1)))
    simp only [← div_eq_inv_mul] at this
    exact this
variable (cm : w276988.w296332 F) (w626589 : w463310.w609263 F) (va : w463310.w026662 F S) (wr : w463310.w108483 F S)
include w130284 cm w626589 va wr
theorem w847276 {H : ℕ → ℕ} (hH : ∀ x, F^[30] x ≤ H x) {R R' : ℕ} (sd : w224615 D R) (l : F (F (F R)) ≤ R') : w102134 H (S.C D) R' := by
  have u := w963061 G
  have w079641 := (u _).trans l
  have l1 := (u _).trans w079641
  have w702372 := (u _).trans l1
  have w166225 : ∀ x, w524132 x → v080436 3 x := fun x b => ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
  have s1 := w892406 sd (u R)
  have N := nm.nm D 3 R sd (w166225 R sd.1)
  obtain ⟨k, w456038, bs⟩ := N.bs
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨y, m, a, e⟩ := cm D R _ sd le_rfl
  have w093081 : w145145 D (F R) y := ⟨⟨m.1, e⟩, a⟩
  obtain ⟨t, Q, t0, h⟩ := wr D 3 _ s1 (w166225 _ s1.1) c k w456038 bs
  have cN : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have : w219439 (w407511 s1.1) c.N 0 := ⟨cN.trans s1.2.1.1⟩
  have : w219439 (w407511 s1.1) k 0 := ⟨w456038⟩
  have : w219439 (w407511 s1.1) ((S.C D).r 3) 0 := ⟨N.r⟩
  refine ⟨w892406 sd w702372, w561525.w893988 ((w626589 D R sd).1.gen R le_rfl 3 (w166225 R sd.1)) l1, w203318 N.ζ l1, w933837 (co G nm s1 (w166225 _ s1.1) w093081) l, c, k, t⁻¹, y,
    (w561525.w992810 bs).2, (w561525.w337339.v191352 G (w294069 s1.1 _)).trans w079641, ⟨inv_ne_zero t0, fun I => ⟨Q I, by rw [mul_comm]; exact (h I).1,
      fun ν => w203318 ((h I).2.1 ν) w079641, fun x v => (congrArg (t⁻¹ * ·) ((h I).2.2 x v)).trans (inv_mul_cancel_left₀ t0 _)⟩⟩, w093081.mono l1,
    fun B b q lq α p d s => w978985 lv it cn sl ho w924829 w599009 w059456 G nm w626589 va (w892406 sd (w702372.trans b)) (w561525.w992810 bs).2 (w456038.trans (l1.trans b))
      (N.r.trans (l1.trans b)) (w093081.mono (l1.trans b)) lq p d s (hH B)⟩
theorem v955376 (D : w063846) (R : ℕ) (sd : w224615 D R) : w102134 (w733626^[3] F) (S.C D) (w733626^[3] F R) := by
  rw [w561525.w433148]
  exact w847276 lv it cn sl ho w924829 w599009 w059456 w130284 G nm cm w626589 va wr (w429721 G (by norm_num)) sd (w429721 G (j := 3) (by norm_num) R)

end w399838.w624951.w207268
