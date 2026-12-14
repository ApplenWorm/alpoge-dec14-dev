import P.M71725
import P.M76106
import P.M22433

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w909151
open w581521 w581521.w063846 w399838.K MvPolynomial Matrix w581521.W.w438850 w581521.w632733.A w581521.w632733.K w581521.w926680.w386578 w581521.w964983.P
open W (Int v658437 v426578)
open w926680.w794653 (w484330)
variable {D : w063846} {M w r j h Δ N δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {f : w295602 D.n ℝ → ℂ} {β : Fin (v426578 D) → w295602 D.n ℂ}
  {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ}
theorem w717306 (w925231 : w006228) (m0 : 0 < M) (w894543 : 3 ∣ M) (hf : D.w387038 M 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  obtain ⟨_, θ, _, b⟩ := w925231 D M m0 w894543
  obtain ⟨k, -, hk⟩ := b.full
  obtain ⟨P, p, e⟩ := (hk 0 f).1 hf
  exact ⟨_, fun y m => by rw [e y m, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 p.totalDegree_le), eval_C]⟩
theorem w382937 {k : ℕ} (w845117 : ∀ n (f : _ → Fin n → ℂ), (∀ i, D.w387038 M k (f · i)) → w670450 D f → n ≤ N) : ∃ n ≤ N, (∃ η : _ → Fin n → ℂ,
    (∀ i, D.w387038 M k (η · i)) ∧ w670450 D η) ∧ ∀ η : _ → Fin n → ℂ, (∀ i, D.w387038 M k (η · i)) → w670450 D η → ∀ f, D.w387038 M k f →
      ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i := by
  classical
  let P := fun n => ∃ η : _ → Fin n → ℂ, (∀ i, D.w387038 M k (η · i)) ∧ w670450 D η
  refine ⟨_, Nat.findGreatest_le (P := P) N, Nat.findGreatest_spec (P := P) N.zero_le ⟨fun _ => 0, (·.elim0), linearIndependent_empty_type⟩,
    fun η a b f hf => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := fun i (y : D.X) => η y i) (x := fun y => f y)).1 (by_contra fun n => by
    have p : P (_ + 1) := ⟨fun y => Fin.cons (f y) (η y), fun i => by cases i using Fin.cases; exacts [hf, a _], by
      unfold w670450
      convert LinearIndependent.finCons b n using 1
      funext i
      cases i using Fin.cases <;> rfl⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (p.elim fun g u => w845117 _ g u.1 u.2) p)
  exact ⟨c, fun y m => by simpa using (congrFun e ⟨y, m⟩).symm⟩
theorem w413510.wt (S : w413510 D M w z) (w925231 : w006228) {n : ℕ} {η : _ → Fin n → ℂ} (h0 : 0 < h) (a : ∀ i, D.w387038 M (w * h) (η · i))
    (b : ∀ f, D.w387038 M (w * h) f → ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i)
    (dec : ∀ j f, D.w387038 M (w * j) f → ∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.w387038 M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) :
    v568754.w654877 D M η (w * h) := by
  have p1 : ∀ f, D.w387038 M (w * h) f → ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous 1 ∧ ∀ y ∈ D.X, f y = eval (η y) P := fun f hf =>
    (b f hf).elim fun c e => ⟨_, w999481 (fun p : Unit × _ => c p.2) (), fun y m => (e y m).trans (w547439 (fun p : Unit × _ => c p.2) (η y) ()).symm⟩
  have k : ∀ d ≤ h, ∀ φ, D.w387038 M (w * d) φ → ∀ i (c : MvPolynomial (Fin r) ℂ), c.IsHomogeneous (h - d + h * i) →
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1) ∧ ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P := fun d l φ q i => by
    induction i with
    | zero => exact fun c u => p1 _ (by simpa only [← mul_add, mul_zero, add_zero, Nat.sub_add_cancel l] using w186267 (S.ev u) q)
    | succ i ih =>
      intro c u
      rw [← mem_homogeneousSubmodule, mul_add_one, ← add_assoc, ← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
        homogeneousSubmodule_one_pow] at u
      refine Submodule.mul_induction_on (C := fun c => ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1 + 1) ∧
        ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P) u (fun c u c' u' => ?_) fun c c' ⟨P, u, v⟩ ⟨P', u', v'⟩ =>
          ⟨_, u.add u', fun y m => by rw [map_add, add_mul, v y m, v' y m, map_add]⟩
      obtain ⟨⟨P, u, v⟩, P', u', v'⟩ := And.intro (ih c u) (p1 _ (S.ev u'))
      exact ⟨_, u.mul u', fun y m => by rw [map_mul, mul_right_comm, v y m, map_mul, ← v' y m]⟩
  refine ⟨Nat.mul_pos S.w579066 h0, fun j f => ⟨fun hf => ?_, fun ⟨P, p, e⟩ => w212795 (w001615 (wt := 1) (by simpa using a) p) e⟩⟩
  obtain _ | j := j
  · exact (w717306 w925231 S.m0 S.w894543 hf).elim fun c e => ⟨C c, isHomogeneous_C _ c, fun y m => (e y m).trans (eval_C c).symm⟩
  obtain ⟨m, d, c, φ, e1, e2⟩ := dec _ f (mul_assoc w h _ ▸ hf)
  choose P u v using fun t => k _ (e1 t).1 _ (e1 t).2.2 j _ (by
    convert (e1 t).2.1 using 1
    have := (e1 t).1
    rw [mul_add_one]; omega)
  exact ⟨_, IsHomogeneous.sum Finset.univ P _ fun t _ => u t, fun y m => by simp only [e2 y m, v _ y m, map_sum]⟩
variable (c : w688233 D β cd)
include c
theorem w413510.v294300 (S : w413510 D M w z) {A₀ : Matrix (Fin (v426578 D + 1)) (Fin r) ℂ} (ind : v658437 D.X fun y => A₀ *ᵥ z y)
    (it : ∀ k f, D.w387038 M (w * k) f → Int D.X Set.univ k f fun y => A₀ *ᵥ z y) (hf : D.w387038 M (w * j) f)
    (dg : w943908 D.X (w788783 j) (fun y o => o.elim (f y) (z y)) (v426578 D) Δ) : ∃ n ≤ Δ * (v426578 D + 1) ^ v426578 D, ∃ p : ℕ → MvPolynomial (Fin r) ℂ,
      (∀ i, (p i).IsHomogeneous ((n - i) * j)) ∧ ∀ y ∈ D.X, f y ^ n + ∑ i : Fin n, eval (z y) (p i) * f y ^ (i : ℕ) = 0 := by
  have w419095 := S.w419095 hf
  have := c.v202846 w419095.w357546
  let g : Fin (v426578 D + 1) → MvPolynomial (Option (Fin r)) ℂ := fun o => ∑ i, C (A₀ o i) * X (some i)
  have g1 : ∀ o, IsWeightedHomogeneous (w788783 j) (g o) 1 := fun o => IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X ℂ _ (some i))
  have g2 : (fun y o => eval (fun o : Option _ => o.elim (f y) (z y)) (g o)) = fun y => A₀ *ᵥ z y := by
    funext y o; simp [g, mulVec, dotProduct]
  obtain ⟨-, n, n1, H, w097175, w269440⟩ := v182749 dg _ ((w390991 g1).2 (g2 ▸ ind)) j (fun o => o.elim (X none) g)
    (fun o => by cases o; exacts [isWeightedHomogeneous_X ℂ _ none, g1 _]) fun T t s => gen T fun o =>
      w866055 (a := 1) (k := w788783 j o) g1 ((one_mul (w788783 j o)).symm ▸ isWeightedHomogeneous_X ℂ _ o) (by
        rw [g2]; simpa only [eval_X] using it _ _ (w419095.w357546 o)) t s
  refine ⟨n, n1, fun i => aeval (L fun p => A₀ p.1 p.2) ((optionEquivLeft ℂ _ H).coeff i), fun i => w516044 _ (w097175.co i), fun y m => ?_⟩
  have := (w992355 H _).trans ((w750584 _ _ H).symm.trans (w392670.1 ((w269440 H).2 dvd_rfl) (fun o : Option _ => o.elim (f y) (z y)) ⟨y, m, 1, by simp⟩))
  rw [v657442, Polynomial.eval_map, w097175.mon.as_sum, w097175.deg, show _ ∘ some = _ from congrFun g2 y, Finset.sum_range] at this
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Option.elim, eval_X] at this
  simp only [w115095]
  exact this
theorem v036057 {g : w295602 D.n ℝ → ℂ} (a : D.w750543 f) (b : D.w750543 g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, g y ≠ 0 → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  exact (c.w979629 a b fun y m => mul_eq_zero.2 (or_iff_not_imp_right.2 (e y m))).resolve_right fun k => n.elim fun y m => m.2 (k y m.1)
theorem w413510.w992810 (S : w413510 D M w z) (cn : w964983.w731612) (w092225 : w964983.w388141) (w344810 : w569026.w624149) (w925231 : w006228) (f1 : w569026.w219593) {F : ℕ → ℕ} (g : w265480 F) {B m : ℕ}
    (Q : w161096 F D B) (w734432 : M ≤ B) (m0 : 0 < m) (m1 : m ≤ B) (w247127 : w ≤ F^[4] B) (r1 : r ≤ F^[4] B) (va : Val F^[9] D B z) :
    ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ w733626 F B ∧ w890150 D M w η ∧ Val (w733626 F) D B η := by
  classical
  have w774495 := Q.sd.1
  have up : ∀ j B', B ≤ B' → B ≤ F^[j] B' := fun j B' b => b.trans (w429721 g j.zero_le B')
  have : w219439 (w601798 g w774495) w 4 := ⟨w247127⟩
  have : w219439 (w601798 g w774495) M 0 := ⟨w734432⟩
  have : w219439 (w601798 g w774495) m 0 := ⟨m1⟩
  have : w219439 (w601798 g w774495) D.n 0 := ⟨Q.sd.2.1.1⟩
  have : w219439 (w601798 g w774495) (v426578 D) 0 := ⟨w569026.w725121.w221502.trans Q.sd.2.1.1⟩
  have : w219439 (w601798 g w774495) (F (F^[2] B)) 3 := ⟨le_rfl⟩
  have w325772 := w569026.w725121.w441847 (D := D) S.m0 S.w894543
  have w845117 := fun k n (f : _ → Fin n → ℂ) (a : ∀ i, D.w387038 M k (f · i)) =>
    Q.dim _ (up 2 B le_rfl) _ k n f (w157467 w325772 (o097893 (w601798 g w774495) _ 2)) fun i => w484330.2 (a i)
  have dg : ∀ (σ : Type) wt (u : _ → σ → ℂ), (∀ o, D.w387038 M (w * wt o) (u · o)) → w943908 D.X wt u (v426578 D) (F (F^[2] B) * w ^ v426578 D) :=
    fun σ wt u a j n P p q => (w845117 _ n (fun y i => eval (u y) (P i)) (fun i => w001615 a (p i)) q).trans (by
      rw [mul_assoc, ← mul_pow, mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left S.w579066 _) _))
  obtain ⟨A₀, ind, it⟩ := f1 D M w r z S.m0 S.w894543 S.w579066 S.w357546 S.w236842
  replace it := fun k f (a : D.w387038 M (w * k) f) => it _ _ k f w325772 (w484330.2 a)
  obtain ⟨δ, 𝒟, w930011, d1, d0, nm⟩ := w536022.w948172 _ _ _ _ D.X z (fun j j' P P' a b e => c.w979629 (S.ev a).1.1 (S.ev b).1.1 fun y m =>
    (map_mul _ _ _).symm.trans (e y m)) (dg _ 1 z (by simpa using S.w357546)) ⟨A₀, ind⟩
  have eq := fun j f (a : D.w387038 M (w * j) f) => S.v294300 c ind it a (dg _ _ _ (S.w419095 a).w357546)
  have w892391 : w219439 (w601798 g w774495) (F (F^[2] B) * w ^ v426578 D * (v426578 D + 1) ^ v426578 D) 7 := ⟨o097893 _ _ 7⟩
  beta_reduce at nm
  generalize F (F^[2] B) * w ^ v426578 D * (v426578 D + 1) ^ v426578 D = n₀ at w892391 eq nm w930011
  have w002111 : w219439 (w601798 g w774495) ((ack 5)^[8] (n₀ + v426578 D + 16)) 10 := ⟨((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y
    (by omega : 5 ≤ 6)) 8 _).trans ((w599283 (by omega : 8 ≤ 9) _).trans ((g.le _).trans ((g.mono (o097893 (w601798 g w774495) _ 9)).trans ((w601798 g w774495).v639272 9).ge)))⟩
  generalize (ack 5)^[8] (n₀ + v426578 D + 16) = N₀ at w002111 nm
  obtain ⟨h, hh⟩ : ∃ h, h = m * (N₀ + 1) := ⟨_, rfl⟩
  have h1 : N₀ < h := hh ▸ Nat.le_mul_of_pos_left _ m0
  have : w219439 (w601798 g w774495) h 12 := ⟨hh ▸ o097893 _ _ 12⟩
  have dec : ∀ j f, D.w387038 M (w * j) f → (∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.w387038 M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) ∧
      ∃ R : MvPolynomial (Fin r) ℂ, R.IsHomogeneous (δ + j) ∧ ∀ y ∈ D.X, eval (z y) R = f y * eval (z y) 𝒟 := fun j f a => by
    obtain ⟨i, P, P', p1, p2, w042049, w182631⟩ := S.w448229 c w925231 (fun k f a => w495695 (it k f a)) a
    obtain ⟨m, d, e, R, e1, e2⟩ := nm j f i P P' (w495695 (it j f a)) p1 p2 w042049 w182631
    choose φ w694113 w033666 using fun t => S.w676138 c cn w092225 w344810 (e1 t).2.2.2.1 d1 d0 (e1 t).2.2.2.2
    have w574061 : D.w750543 fun y => f y - ∑ t, eval (z y) (e t) * φ t y := (v549765 D).sub_mem a.1.1
      (w473002 _ fun t => (w186267 (S.ev (e1 t).2.2.1) (w694113 t)).1).1
    have w727708 := fun y m => sub_eq_zero.1 (v036057 c w574061 (S.ev d1).1.1 d0 (fun y m n => (mul_eq_zero.1 (v036057 c ((v549765 D).mul_mem w574061 (S.ev d1).1.1)
      (S.ev p2).1.1 w042049 (fun y m n => by
        simp only [Pi.mul_apply, sub_mul, e2 y m n, Finset.sum_mul, w033666 _ y m, mul_assoc, sub_self]) y m)).resolve_right n) y m)
    refine ⟨⟨m, d, e, φ, fun t => ⟨(e1 t).1.trans h1.le, (e1 t).2.2.1, w694113 t⟩, w727708⟩, ∑ t, e t * R t, IsHomogeneous.sum _ _ _ fun t _ => ?_,
      fun y m => by simp only [map_sum, map_mul, w727708 y m, Finset.sum_mul, w033666 _ y m, mul_assoc]⟩
    convert (e1 t).2.2.1.mul (e1 t).2.2.2.1 using 1
    have := (e1 t).2.1
    omega
  obtain ⟨r₀, r2, ⟨w009972, a1, a2⟩, sp⟩ := w382937 (w845117 (w * h))
  have : w219439 (w601798 g w774495) r₀ 16 := ⟨r2.trans (o097893 _ _ 16)⟩
  choose n n1 p p1 p2 using fun t => eq h _ (a1 t)
  choose R w588463 w678882 using fun t => (dec h _ (a1 t)).2
  obtain ⟨N, hN⟩ : ∃ N, N = (n₀ + h + 1) * (n₀ + 1) := ⟨_, rfl⟩
  have : w219439 (w601798 g w774495) N 15 := ⟨hN ▸ o097893 _ _ 15⟩
  have w966260 : ∀ t, (δ + h) * n t + (δ + h) + n t < N := fun t => by
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right w930011 h) (n1 t), n1 t]
  have N2 : δ + h < N := by nlinarith [Nat.zero_le ((n₀ + h + 1) * n₀)]
  have l : ∀ t, n t ≤ N := fun t => by have := w966260 t; omega
  obtain ⟨u₁, u1⟩ := w300576 (N := N) d1 (by omega)
  choose w188269 w780697 using fun t => w300576 (w588463 t) N2
  choose u₃ w991243 using fun t (i : Fin N) => w300576 (N := N) (p1 t i) (by
    nlinarith [w966260 t, Nat.mul_le_mul_right h (Nat.sub_le (n t) i), Nat.zero_le (δ * n t)])
  choose s s0 s1 using fun y : {y // w145145 D (F (F^[16] B)) y} => (va _ ((up 16 B le_rfl).trans (w963061 g _)) y y.2).2
  have w846178 : ∀ j ≤ N, ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j → ((∀ y : D.X, eval (z y) P = 0) ↔ ∀ y, eval (s y • z y) P = 0) :=
    fun j l P a => ⟨fun e y => by rw [w615984 a, e ⟨y, y.2.1.1⟩, mul_zero], fun e y => Q.w345994 _ (up 16 B le_rfl) _ _
      ((Nat.mul_le_mul_left w l).trans (o097893 (w601798 g w774495) _ 16)) _ (w157467 w325772 (o097893 (w601798 g w774495) _ 16)) (w484330.2 (S.ev a)) (fun y m =>
        (mul_eq_zero.1 ((w615984 a _ _).symm.trans (e ⟨y, m⟩))).resolve_left (pow_ne_zero _ (s0 _))) y y.2⟩
  have t1 := fun t => (le_of_add_le_left (le_of_add_le_left (w966260 t).le))
  obtain ⟨⟨v₁, v₂, v₃⟩, v1, v2⟩ := (w164460.v159054 (l := l) (x := fun y : D.X => z y) (p := (u₁, w188269, u₃)) ⟨fun e => d0.elim fun y m => m.2 (u1 ▸ e ⟨y, m.1⟩),
    fun a e => funext (Fintype.linearIndependent_iff.1 a2 a (funext fun y => by
      simpa using v036057 c (w249380 Finset.univ fun t _ => w793679 (a t) (a1 t)).1.1 (S.ev d1).1.1 d0 (fun y m n => mul_right_cancel₀ n (by
        simpa only [w780697, w678882 _ y m, Finset.sum_mul, mul_assoc, zero_mul] using e ⟨y, m⟩)) y y.2)), fun t y => by
      rw [← zero_mul (eval (z y) 𝒟 ^ n t), ← p2 t y y.2, add_mul, Finset.sum_mul]
      simp only [u1, w780697, w678882 _ _ y.2, mul_pow]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [show v080706 ((n t - i) * h) _ = p t i from w991243 t (i.castLE (l t)), ← pow_mul_pow_sub (eval (z y) 𝒟) i.2.le]
      ring⟩ t1 N2.le w846178).w644784 (R := F^[26] B) ((w601798 g w774495).w774495 26) ((Fintype.card_fin r).le.trans (r1.trans (w429721 g (by omega) B)))
    (o097893 (w601798 g w774495) _ 26) (o097893 (w601798 g w774495) _ 26) fun y i => s1 y i.1
  obtain ⟨v3, w490815, w269817⟩ := v1.v159054 (x' := fun y : D.X => z y) t1 N2.le fun j l P a => (w846178 j l P a).symm
  replace v3 : ∃ y ∈ D.X, eval (z y) (v080706 δ v₁) ≠ 0 := by simpa using v3
  have v6 : ∀ t, ∀ y ∈ D.X, ∀ τ, eval (z y) (v080706 δ v₁) ≠ 0 → eval (z y) (v080706 (δ + h) (v₂ t)) = τ * eval (z y) (v080706 δ v₁) →
      τ ^ n t + ∑ i : Fin (n t), eval (z y) (v080706 ((n t - i) * h) (v₃ t (i.castLE (l t)))) * τ ^ (i : ℕ) = 0 := fun t y m τ a e => by
    refine mul_right_cancel₀ (pow_ne_zero (n t) a) ?_
    rw [zero_mul, ← w269817 t ⟨y, m⟩, add_mul, Finset.sum_mul]
    simp only [e, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pow_mul_pow_sub (eval (z y) (v080706 δ v₁)) i.2.le]
    ring
  choose η w747348 w583709 using fun t => S.w676138 c cn w092225 w344810 (w045846 _ (v₂ t)) (w045846 _ v₁) v3 (w110703 (fun i => w045846 _ _) fun y m =>
    v6 t y m.1 _ m.2 (div_mul_cancel₀ _ m.2).symm)
  have w462446 : w670450 D fun y t => η t y := Fintype.linearIndependent_iff.2 fun a e => congrFun (w490815 a fun y => by
    simpa [w583709 _ _ y.2, ← mul_assoc, ← Finset.sum_mul] using Or.inl (by simpa using congrFun e y))
  have w810668 := sp _ w747348 w462446
  refine ⟨w * h, r₀, fun y t => η t y, (hh ▸ dvd_mul_right m _ : m ∣ h).mul_left w, o097893 (w601798 g w774495) _ 99,
    ⟨w462446, S.wt w925231 (by omega) w747348 w810668 fun j f a => (dec j f a).1⟩, fun B' b y k => ?_⟩
  obtain ⟨z0, σ, w118748, σ1⟩ := va B' b y k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
  obtain ⟨a, e⟩ := w810668 _ (mul_comm h w ▸ w638585 (S.w357546 i) h)
  have w097175 : ∀ x j, x ≤ F^[j] B → j ≤ 33 → x ≤ F^[33] B' := fun x j a l => a.trans ((w045524 g j b).trans (w429721 g l B'))
  refine ⟨fun o => pow_ne_zero h hi (by simp [e y k.1.1, show ∀ t, η t y = 0 from congrFun o]), σ ^ h, pow_ne_zero h w118748, fun t =>
    w203318 (v485831 (c := fun i : Fin (n t) => v₃ t (i.castLE (l t))) (x := σ • z y) (e := fun i => (n t - i) * h) (le_trans w774495 (up 33 B' b))
      ((Fintype.card_fin r).le.trans (w097175 _ 4 r1 (by omega))) (w097175 _ 15 (o097893 (w601798 g w774495) _ 15) (by omega))
      ((l t).trans (w097175 _ 15 (o097893 (w601798 g w774495) _ 15) (by omega))) (fun q => w203318 (v2 (.inr (.inr (t, q.1.castLE (l t), q.2))))
        (w097175 _ 33 ((w014652 g 7 _).trans (Function.iterate_add_apply F 7 26 B).ge) le_rfl)) (fun q => w203318 (σ1 q.1) (w429721 g (by omega) B')) ?_)
      ((w014652 g 3 _).trans ((Function.iterate_add_apply F 3 33 B').ge.trans (w429721 g (by omega) B')))⟩
  rw [← mul_zero ((σ ^ h) ^ n t), ← v036057 c ((v549765 D).add_mem (w638585 (w747348 t) (n t)).1.1 (w473002 _ fun i => (w186267 (S.ev (w045846 _ _))
    (w638585 (w747348 t) _)).1).1) (S.ev (w045846 δ v₁)).1.1 v3 (fun y m a => v6 t y m _ a (w583709 t y m)) y k.1.1, Pi.add_apply, mul_add,
    Finset.mul_sum, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [w615984 (w045846 _ _), mul_comm _ h, pow_mul, ← pow_sub_mul_pow (σ ^ h) i.2.le]
  ring
omit c in
theorem pull (w925231 : w006228) (w059037 : w632733.w363655) (cn : w964983.w731612) (w092225 : w964983.w388141) (w344810 : w569026.w624149) (f1 : w569026.w219593) (w293545 : w577989) (w633310 : w823841)
    {F : ℕ → ℕ} (g : w265480 F) : w116636 F := by
  intro D R Q s B b M m v m0 m1
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, c⟩ := w632733.K.ex w059037 hβ
  obtain ⟨Γ, l, k, r, u, S⟩ := s B b M v
  obtain ⟨w, r, z, S, w247127, r1, va⟩ := v073241 cn w092225 w293545 w633310 g (w892406 Q.sd b) v (Q.gen B b M v) l S
  exact S.w992810 c cn w092225 w344810 w925231 f1 g (Q.mono (fun _ => le_rfl) b) v.2.2 m0 m1 w247127 r1 va
omit c in
theorem w633310 (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020) : w823841 := by
  exact fun _ _ _ _ _ => w337339.w712161 lv w924829 w599009 w059456

end w399838.w561525.w909151
