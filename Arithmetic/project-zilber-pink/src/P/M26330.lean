import P.M98183
import P.M44887

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix Polynomial
open L (w954675)
open w692049 (v080436 w277309 w962158)
open w851932 (w022064 w937951)
open w399838.w958190 (v817012 v799669)
theorem w264250 (w110666 : E.w416950) (aut : w851932.w851079) : w399838.w958190.w259772 := fun D C p hp e h3 w905775 c2 w915672 r₀ c₁ c' w597550 w361913 red w857745 w575353 hc
    P b γ u E f x W 𝔱 δ₀ δ bs mk w573261 w265582 => by
  replace w857745 := w857745.2
  have w942729 := w654367 D.n (v817012 D.n) (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  generalize v799669 D.n (v817012 D.n) = w383179 at w942729 hc
  obtain ⟨w085608, -, hδ, w451624, ⟨N, -, w385843⟩, ⟨-, -, A, -, dA, -⟩, w512468, fr⟩ := w265582.frob
  have w166225 : ∀ M, 0 < M → M.Coprime p → v080436 p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.w915672 h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.v054060 hp.out (fun M => w342685 p (w277309 (W (3 * M)).1)) fun M M' a b c => w014140 hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((w265582.w555095 _ (w166225 M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (w166225 M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.w558873 h3 fun M a b => ⟨_, (w265582.w555095 _ (w166225 M a b)).1, lw M a b⟩
  replace lw : ∀ M, v080436 p M → w929197 M (w342685 p (w277309 (W M).1)) w := fun M l => w206640.2 fun q =>
    (w206640.1 (w014140 hp.out ((w265582.w555095 M l).2 _ (w166225 M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (w206640.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, w661122⟩ := (w857745 _ wK.1).1
  obtain ⟨γ, rfl⟩ := (w857745 _ bs.2.2.2.1.1).1.1
  have w080424 := w475503 wK
  have w915672 : w851932.w153377 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := w265582.one 0
    obtain ⟨-, -, w247127, w187560, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z w512847 using fun i j => dvd_sub (w247127 i j) (w187560 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (w512847 i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [w418333, ← mul_smul_comm]
    refine ((v665522 (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (w277309 V⁻¹.1 * ·) (show w277309 V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize w277309 V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [w277309, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x w265582.tor.1.1 δ hδ.1 w385843.2.1 (w578470 w265582.tor.1.2.2 w451624)
  have fr : w.1 * w342685 p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := w773678 hp.out h3 fun M l => w206640.2 fun q => by
    have i := w466087 (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := w206640.1 (w480588 hp.out (fr M l)) q
    rw [w439922, w418333, w439922, w324053, w904070, w904070] at k
    rw [Nat.cast_one, one_smul, w904070] at i
    have a := w206640.1 (lw M l) q
    exact ((a.symm.w040872 (w238908 (norm_nonneg _)) (norm_nonneg _) (w433190.1 w080424 q).1 i).trans k).trans (((w206640.1 (w573261 M l.1 l.2.2) q).v100079
      (norm_nonneg _) (w688415 _) w573261.int _).w040872 a (norm_nonneg _) ((w688415 _).pow _) (w433190.1 w080424 q).1)
  have cm : ∀ y : (w427199 D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ w381933 e γ 1 η → Commute (w⁻¹ * η * w) (w705934 p y) := fun y m η c =>
    Units.ext (w672386 s w915672 w085608 (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have w456816 : (1 : U D.n p).1 ∈ w234091 D p ∧ v035323 P (P.v475459 (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.w676386 K.w290344, (w560685 (P := P)).symm ▸ (red.1 P ok).1, .one_right _⟩
  have w857491 : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, w857491 (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ w512468⟩, trivial⟩
  have iR : ∀ b ∈ w816339 δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (w566685.1 m), by
    have := w851932.w729108 (P := (p : ℚ) ^ c₁ • X) (w566685.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := w851932.den s
  replace w942729 := fun Q w565278 => w942729 p _ ((1 * p) ^ w905775) Q δ s w915672 (pow_pos hp.out.pos c₁) (by positivity) w565278 iR fun t y F a l => by
    obtain ⟨i, m768693, j, w353001, ne, k⟩ := w782240 w110666 w597550 h3 w361913 wK.1 w080424 (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, w456816, w661122, ((w318890 (α := 1) (w739145 (K.w089934 n0))).mul w080424).v376620
      (by rw [map_one, one_mul]), fun q => (w433190.1 ((w080424.v308409.mul (w475503 bs.2.2.2.1)).mul w080424) q).1, (w080424.v308409.mul w080424).v376620 (by rw [mul_one])⟩ wK.1 (w806074 δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, w566685.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨w085608, P, a', b⟩, c⟩ := a i m; ⟨⟨b ▸ (mp P a').1.2.2, (aut D x w265582.tor.1.1 _ (b ▸ (mp P a').1.2.2.1)
          ((isUnit_iff_isUnit_det _).1 (y i).isUnit).ne_zero (w578470 w265582.tor.1.2.2 fun z k => b ▸ (mp P a').2 z (w451624 z k))).2.1, w085608, fun j m' =>
          let ⟨⟨_, P', _, b'⟩, _⟩ := a j m'
          (show Commute (y j) (y i) from Units.ext (show (y j).1 * (y i).1 = (y i).1 * (y j).1 by
            rw [b, b', ← map_mul, mul_comm, map_mul])).map (w705934 p)⟩, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, m768693, j, w353001, ne, fun q a => (by group : w⁻¹ * (w * w705934 p ((y i ^ v817012 D.n)⁻¹ * y j ^ v817012 D.n) * w⁻¹) * w = w705934 p ((y i ^ v817012 D.n)⁻¹ * y j ^ v817012 D.n)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, w560602, w531508⟩ := w942729 p (by omega)
  obtain ⟨F', Δ', -, w747348, -, w462446, w810668, w623347⟩ := w942729 (p * F) (by nlinarith)
  have k : ∀ o ∈ w806074 δ, ∃ j, ∀ i, ∃ A, w277309 A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := w557443 (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [w237476 0, map_zero, w556455, Nat.cast_mul]
      refine w061686.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((w783424 a3).2 (w623347 q (fun c' => q.1.2.not_dvd_one (w747348.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (w968726 q _))
      · rw [mul_comm, mul_smul]
        exact ((w783424 w462446).2 (w531508 q c o m)).mono ((mul_one _).trans_le (w968726 q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (w693582 (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', w223984, y2, w501625⟩ := v791575 s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, w456038⟩ := k _ (w438876 (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', w475049⟩ := k _ (w438876 (P := P') fun b => by
    rw [w501625, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (w566685.2 (w851932.v482624 starRingAut (w566685.1 b.2)))).2)
  obtain ⟨A, w456038⟩ := w456038 j'
  obtain ⟨B, w475049⟩ := w475049 j
  rw [← y2, coe_units_inv, w223984, add_comm] at w475049
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at w456038 w475049
  refine ⟨Δ * Δ', ?_, _, by positivity, w385843.2.1, A, B, w456038, w475049⟩
  rw [show p * F * (1 * p) ^ w905775 * p ^ c₁ = F * p ^ (1 + w905775 + c₁) by ring] at w810668
  rw [show p * (1 * p) ^ w905775 * p ^ c₁ = p ^ (1 + w905775 + c₁) by ring] at a2 w560602
  refine (Nat.mul_le_mul w560602 (w810668.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (w383179 + 1), ← pow_add, ← pow_mul]
  exact w857491 (by omega)

end w581521.w380013.w710869
