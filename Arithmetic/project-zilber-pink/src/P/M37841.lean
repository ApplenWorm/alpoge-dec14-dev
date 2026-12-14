import P.M97992
import P.M80529
import P.M23118
import P.M40914

set_option autoImplicit false
noncomputable section
namespace w399838.M.w564252
open Matrix w581521 w581521.L w581521.w243304 w581521.w882884.w915899 MvPolynomial w060607 Pointwise
open w933418 (v921748 w940399 w277309 v083616 v159054)
variable {D : w063846} {F : ℕ → ℕ} {b d : ℕ} {g a : w427199 D.n ℚ} {x : w295602 D.n ℝ}

open w581521.v783488 w581521.H w581521.H.w204819 in
theorem w262075 (bs : w006228) (w497427 : w581521.F.w973823) (al : w655437) (w331580 : w581521.F.w410663) (w548667 : w721953) (hx : x ∈ D.X) (f : w295602 D.n ℝ → ℂ)
    (hF : ∀ 𝓡 : Subalgebra ℂ (w295602 D.n ℝ → ℂ), N.w019269.w863079 𝓡 v337716 → f ∈ 𝓡) (z : ∀ γ ∈ D.w499190 3, f (v089970 γ x) = 0) : ∀ y' ∈ D.X, f y' = 0 := by
  intro y' hy'
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D 3 three_pos dvd_rfl
  have a1 : ∀ x : w295602 D.n ℝ, v089970 1 x = x := fun x => (congrArg (· *ᵥ x) w533388).trans (one_mulVec x)
  have n0 : D.w496948 ⊤ D.y₀ := ⟨w851393.w347119, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
  have hW := (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, w165243, k⟩ := w548667 D 3 _ θ 𝒯 three_pos dvd_rfl hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub, -⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, w911673⟩ := (w331580 D U y t.1).2 3 _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
  have h7 : D.X ⊆ D.v460018 U y := by
    have := Set.image_mono (f := v089970 γ⁻¹) (show D.X ⊆ _ from fun x m => w911673 ⟨m, w889875⟩)
    rwa [(w851393.w206181 (inv_mem hγ)).2, ← w963817, inv_mul_cancel, v834731] at this
  obtain ⟨z₁, w674330, e1⟩ := w233520 w497427 t.1 (h7 hx)
  obtain ⟨z₂, w399631, e2⟩ := w233520 w497427 t.1 (h7 hy')
  have := k f (hF 𝓡 w165243) _ (k f (hF 𝓡 w165243) x (fun γ m => z γ (le m)) y hy _ (neg_mem w674330)) y hy _ w399631 1 (one_mem _)
  rwa [a1, e1, mulVec_neg, w846479, mulVec_mulVec y, mul_eq_one_comm.1 (w426225 _), one_mulVec, ← e2] at this
theorem w494813 {n : ℕ} (h : 1 ≤ b) : w421579 b (1 : w473129 n) := fun i j => by
  simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp [h]
theorem w209029 {n : ℕ} {A B : w427199 n ℤ} (h : ∀ i j, |A i j| ≤ b) (k : ∀ i j, |B i j| ≤ d) (i j) : |(A * B) i j| ≤ (n * (b * d) : ℕ) := by
  rw [mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ ((b : ℤ) * d) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (k l j) (abs_nonneg _) (Nat.cast_nonneg b))).trans_eq (by simp))
theorem w342855 (j : ℕ) : ∀ γ ∈ {γ ∈ D.w499190 3 | w421579 b γ} ^ j, γ ∈ D.w499190 3 ∧ w421579 ((D.n * b + 1) ^ j) γ := by
  induction j with
  | zero => rintro _ rfl; exact ⟨one_mem _, w494813 le_rfl⟩
  | succ j ih =>
    rw [pow_succ']
    rintro _ ⟨γ, u, β, v, rfl⟩
    have e : D.n * (b * (D.n * b + 1) ^ j) ≤ (D.n * b + 1) ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine ⟨mul_mem u.1 (ih β v).1, fun i l => ⟨(w209029 (fun i l => (u.2 i l).1) (fun i l => ((ih β v).2 i l).1) i l).trans (Nat.cast_le.2 e), ?_⟩⟩
    exact (w209029 (fun i l => ((ih β v).2 i l).2) (fun i l => (u.2 i l).2) i l).trans (Nat.cast_le.2 (mul_comm b _ ▸ e))
theorem w476037 (γ : w473129 D.n) (y) : v337716 (v089970 γ y) = v083616 (w277309 γ.1) *ᵥ v337716 y := by rw [← w887630, w124005]
theorem w482608 (pd : ∀ f : w295602 D.n ℝ → ℂ, (∀ 𝓡 : Subalgebra ℂ (w295602 D.n ℝ → ℂ), N.w019269.w863079 𝓡 v337716 → f ∈ 𝓡) → (∀ γ ∈ D.w499190 3, f (v089970 γ x) = 0) →
    ∀ y' ∈ D.X, f y' = 0) (h : w317122 D 3 b) (o : 1 ≤ b) (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (γ : J → w473129 D.n),
    Fintype.card J ≤ (D.n + 1) ^ k ∧ (∀ j, γ j ∈ D.w499190 3 ∧ w421579 ((D.n * b + 1) ^ ((D.n + 1) ^ k + 1)) (γ j)) ∧
      ∀ y ∈ D.X, ∃ t : J → ℂ, ∑ j, t j • ν k (v337716 (v089970 (γ j) x)) = ν k (v337716 y) := by
  classical
  have ch := v113546 (fun γ : w473129 D.n => ν k (v337716 (v089970 γ x))) (fun γ => (w664078 (v083616 (w277309 γ.1))).imp fun ρ e β => by
    rw [← e, ← w476037, Q.w963817]) (S := {γ ∈ D.w499190 3 | w421579 b γ}) ⟨one_mem _, w494813 o⟩ fun γ u => ⟨inv_mem u.1, fun i j => (u.2 i j).symm⟩
  have fr : Module.finrank ℂ ((Fin k → Option (Fin D.n)) → ℂ) = (D.n + 1) ^ k := by simp
  rw [fr] at ch
  obtain ⟨s, s1, s2, w624511⟩ := exists_linearIndependent ℂ ((fun γ : w473129 D.n => ν k (v337716 (v089970 γ x))) '' ({γ ∈ D.w499190 3 | w421579 b γ} ^ ((D.n + 1) ^ k + 1)))
  have := w624511.finite
  have := Fintype.ofFinite s
  choose γ g1 g2 using fun j : s => s1 j.2
  refine ⟨s, this, γ, w624511.fintype_card_le_finrank.trans_eq fr, fun j => w342855 _ _ (g1 j), fun y m =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by_contra fun n => ?_)⟩
  rw [funext g2, Subtype.range_coe, s2] at n
  obtain ⟨φ, u, v⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine u (pd (fun y => φ (ν k (v337716 y))) (fun 𝓡 r => ?_) (fun β t => v.le ⟨_, ch β (h.1 t), rfl⟩) y m)
  convert sum_mem (t := Finset.univ) fun (f : Fin k → Option (Fin D.n)) _ => 𝓡.smul_mem (prod_mem (t := Finset.univ) fun i _ =>
    show (fun y => (f i).elim 1 (v337716 y)) ∈ 𝓡 by cases f i; exacts [one_mem _, r _]) (φ (Pi.single f 1)) using 1
  funext y
  rw [pi_eq_sum_univ' (ν k (v337716 y))]
  simp [ν, mul_comm]
def v139598 {n : ℕ} (L : w148367 n) {A : Type} [CommRing A] (t i : A) (ξ : w295602 n A) : w427199 n A := t • (i • ad L A ξ - ad L A ξ ^ 2)
def w407988 {n : ℕ} {A : Type} [CommRing A] (P P' : w427199 n A) : A := (P * P' + (1 - P) * (1 - P')).det
theorem w522731 {ι : Type} {ξ : w295602 D.n (MvPolynomial ι ℂ)} (h : ∀ i, ξ i ∈ v804937 ι ^ 1) : w271790 1 (ad D.L _ ξ) := fun i j => by
  rw [w581521.ad, Matrix.sum_apply]
  exact sum_mem fun k _ => show ξ k * ((D.L.c k i j : ℤ) : MvPolynomial ι ℂ) ∈ _ by
    rw [mul_comm, ← zsmul_eq_mul]; exact zsmul_mem (h k) _
theorem w809561 (P : w427199 D.n ℂ) : ∃ Q ∈ v804937 (Fin D.n) ^ (2 * D.n), ∀ y, eval (v337716 y) Q = w407988 P (D.pm y) := by
  have u : w271790 1 (ad D.L (MvPolynomial (Fin D.n) ℂ) X) := w522731 w598701
  have v : w271790 2 (v139598 D.L (C 2⁻¹) (C Complex.I) X) := (((u.w942729 _).up (by decide)).v121055 (by rw [pow_two]; exact u.mul u)).w942729 _
  refine ⟨w407988 (P.map C) (v139598 D.L (C 2⁻¹) (C Complex.I) X), by
    simpa only [zero_add, Fintype.card_fin, w407988] using (((w271790.c (k := 0) P).mul v).add ((w271790.v122109.v121055 (w271790.c (k := 0) P)).mul (w271790.v122109.v121055 v))).det,
    fun y => ?_⟩
  have e : ∀ (t : MvPolynomial (Fin D.n) ℂ) (Y : w427199 D.n (MvPolynomial (Fin D.n) ℂ)), (eval (v337716 y)).mapMatrix (t • Y) = eval (v337716 y) t • (eval (v337716 y)).mapMatrix Y :=
    fun t Y => Matrix.ext fun i j => map_mul (eval (v337716 y)) t (Y i j)
  simp only [w407988, v139598, (eval (v337716 y)).map_det, map_add, map_mul, map_sub, map_one, e, map_pow, eval_C]
  simp only [RingHom.mapMatrix_apply, w882884.w915899.w600122, show (P.map C).map (eval (v337716 y)) = P from Matrix.ext fun _ _ => eval_C _,
    show eval (v337716 y) ∘ X = v337716 y from funext eval_X]
  rfl
theorem w962810 (h : w940399 D D d g) (y) : v083616 g * D.pm y = D.pm (v159054 g y) * v083616 g := by
  have := w320326 h (v337716 y)
  rw [w063846.pm, w063846.pm, w063846.w046811, w063846.w046811, w124005, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two,
    ← mul_assoc, this, mul_assoc, this, mul_assoc]
theorem w389470 (h : w940399 D D d g) (k : w940399 D D b a) (y) : (v083616 g).det * (D.pm y * v083616 g⁻¹ * v083616 a * D.pm y +
    (1 - D.pm y) * v083616 g⁻¹ * v083616 a * (1 - D.pm y)).det = w407988 (D.pm (v159054 g y)) (D.pm (v159054 a y)) * (v083616 a).det := by
  rw [w407988, ← det_mul, ← det_mul]
  congr 1
  have u : v083616 g * D.pm y * v083616 g⁻¹ = D.pm (v159054 g y) := by rw [w962810 h, mul_assoc, w233892 h, mul_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, u, w233892 h, w962810 k]
  simp only [mul_assoc, w962810 k]
theorem w880407 {S : Subring ℂ} (t : 2⁻¹ ∈ S) (i : Complex.I ∈ S) (h : w493594 S (v337716 x)) : v327689 S (D.pm x) :=
  (((v327689.ad h).smul i).v121055 (pow_two (D.w046811 x) ▸ (v327689.ad h).mul (v327689.ad h))).smul t
theorem w584625 {R : ℕ} (h : w436018 ℝ R x) (i) : w123946 R (v337716 x i) := K.P.w174985 Complex.ofRealHom (h (i, ()))
theorem v382616 (bs : w006228) (w497427 : w581521.F.w973823) (al : w655437) (w331580 : w581521.F.w410663) (w548667 : H.w204819.w721953) (fl : K.w259524) (w779923 : w265480 F) (w293067 : w883958 F) : w550986 (w733626 F) := by
  classical
  intro D c 𝔱 R h
  have m : c ∈ D.X := h.2.1.1.1
  have B : w524132 (F R) := h.1.1.trans (w779923.m768693 R)
  have n : D.n ≤ F R := h.1.2.1.1.trans (w779923.m768693 R)
  obtain ⟨J, _, γ, cd, s, sp⟩ := w482608 (w262075 bs w497427 al w331580 w548667 m) ((w293067 D R h.1).2.2 3 three_pos (K.P.v224196 h.1.1)) (K.P.v224196 B) (2 * D.n)
  have w570428 : 2 * D.n ≤ A 1 (F R) := w693945.v665522 (j := 0) B (K.P.v224196 B) n
  have w074350 : (D.n + 1) ^ (2 * D.n) ≤ A 2 (F R) := w693945.w857491 B (w693945.ad (j := 0) B n (K.P.v224196 B)) w570428
  have w809400 : (D.n * F R + 1) ^ ((D.n + 1) ^ (2 * D.n) + 1) ≤ A 4 (F R) :=
    w693945.w857491 B (w693945.up (w693945.ad B (w693945.v665522 (j := 0) B n le_rfl) (w693945.w220534 B (by decide)))) (w693945.ad B w074350 (w693945.w220534 B (by decide)))
  have q : ∀ j, w599178 (A 4 (F R)) (w277309 (γ j).1) := fun j i l => w511838 (((s j).2 i l).1.trans (Nat.cast_le.2 w809400)) (w693945.w220534 B (by decide))
  have st : ∀ j {z : ℂ}, w123946 (w857491^[4] (A j (F R))) z → w123946 (A (1 + j) (F R)) z := fun j z t => w758391 t ((w461592 (w693945.w641148 B)).trans w693945.w400815.le)
  have w556408 : ∀ j i, w123946 (A 6 (F R)) (v337716 (v089970 (γ j) c) i) := fun j i => by
    rw [w476037]
    exact st 5 (w430289 (s := Finset.univ) (f := fun l => v083616 (w277309 (γ j).1) i l * v337716 c l) (by simpa using w693945.v381367 n) fun l _ =>
    st 4 (w722621 (w718058 (q j i l)) (w758391 (w584625 h.2.2.1 l) (w693945.v381367 (w779923.m768693 R))) (w693945.w220534 B (by decide))))
  have := fl Empty _ J (A 7 (F R)) (of fun f j => C (ν (2 * D.n) (v337716 (v089970 (γ j) c)) f)) (w693945.w641148 B) (by simp) (w693945.up (cd.trans w074350))
    fun f j => w907492 (st 6 (w924825 (by simpa using w693945.up w570428) fun i _ => by
      cases f i; exacts [by simpa using M.w436009 (K := ℂ) (w693945.w641148 B) (c := 1) le_rfl, w556408 j _]))
  rw [w693945.w400815] at this
  have le := (w779923.m768693 R).trans (w693945.w620359 (j := 0) w779923 (by decide))
  refine ⟨Finset.univ.image fun j => w277309 (γ j).1, Finset.card_image_le.trans ((cd.trans w074350).trans (w693945.w620359 w779923 (by decide))), fun a u => ?_,
    fun p hp l V w w' d g o k => by_contra fun z => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 u
    exact ⟨w999189 (q j) (w693945.w620359 w779923 (by decide)), 1, w882884.w578897 (s j).1⟩
  have w616812 := fun {z : ℂ} (t : w123946 R z) => w152416 t p hp (le.trans_lt l) V w
  have w674330 := fun {d g} (o : Nat.Coprime d p) (k : w940399 D D d g) => (w717904 (v := ⟨V, w⟩) hp o k).le w454151
  have w399631 : ∀ {d g}, Nat.Coprime d p → w940399 D D d g → w493594 V.toSubring (v337716 (v159054 g c)) := fun o k =>
    (w124005 _ c).symm ▸ (w674330 o k).v821038 fun i => w616812 (w584625 h.2.2.1 i)
  have w514551 := fun {x : w295602 D.n ℝ} => w880407 (x := x) (S := V.toSubring) (w616812 (K.P.w962425 h.1.1 16 le_rfl (by norm_num)))
    (w616812 (K.P.w962425 h.1.1 1 (by decide) (by simp)))
  have w532452 := w514551 fun i => w616812 (w584625 h.2.2.1 i)
  have y : v159054 g c ∈ D.X := k.2.1.2 c m
  obtain ⟨t, e⟩ := sp _ y
  have w321856 : ∀ (t : J → MvPolynomial Empty ℂ) f, constantCoeff ((of (fun f j => C (ν (2 * D.n) (v337716 (v089970 (γ j) c)) f)) *ᵥ t) f) =
      ∑ j, ν (2 * D.n) (v337716 (v089970 (γ j) c)) f * constantCoeff (t j) := fun t f => by simp [mulVec, dotProduct]
  have e' : ∀ f, ∑ j, ν (2 * D.n) (v337716 (v089970 (γ j) c)) f * constantCoeff (C (t j) : MvPolynomial Empty ℂ) = ν (2 * D.n) (v337716 (v159054 g c)) f :=
    fun f => by simpa [mul_comm] using congrFun e f
  obtain ⟨t', e1, e2⟩ := this p hp ((w693945.w620359 w779923 (by decide)).trans_lt l) V w (fun j => C (t j)) fun f μ => by
    rw [Subsingleton.elim μ 0]
    exact ((w321856 _ f).trans (e' f)).symm.subst (motive := (· ∈ V)) (prod_mem fun i _ => by cases f i; exacts [one_mem _, w399631 o k _])
  obtain ⟨Q, w087246, w105579⟩ := w809561 (D.pm (v159054 g c))
  have u := w966512 w087246 fun f => (e' f).symm.trans ((w321856 _ f).symm.trans ((congrArg (fun x => constantCoeff (x f)) e1.symm).trans (w321856 t' f)))
  simp only [w105579] at u
  rw [w407988, show D.pm (v159054 g c) * D.pm (v159054 g c) + (1 - D.pm (v159054 g c)) * (1 - D.pm (v159054 g c)) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (w978733 y).1, det_one] at u
  refine (V.valuation.map_sum_lt one_ne_zero fun j _ => v169275.P.small ?_ (e2 j 0)).ne ((congrArg _ u.symm).trans (map_one _))
  have r : w940399 D D 1 (w277309 (γ j).1) := w882884.w578897 (s j).1
  have r1 := w674330 p.coprime_one_left r
  have r2 := (w882884.w262505 r1.det (w674330 p.coprime_one_left (w991288 r)).det (by rw [← det_mul, w233892 r, det_one, map_one])).1
  rw [← w882884.w747653 r2, mul_comm, ← w887630, ← w389470 k r]
  exact w882884.w582571 (w674330 o k).det (v169275.P.w891295 ((((w532452.mul (w674330 o (w991288 k))).mul r1).mul w532452).add ((((v327689.v122109.v121055 w532452).mul (w674330 o (w991288 k))).mul r1).mul
    (v327689.v122109.v121055 w532452))).det fun t => z ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), t⟩)

end w399838.M.w564252
