import P.M84865
import P.M65894

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.E
open Matrix Complex w581521.L Metric Finset
open W (v699051 w137743 w093127 w739545 w945785 w409063 w225675)
open w964983 (w379299 v376252 w595371)
theorem w203567 (tr : w975152) (w193343 : w738794) (gp : v508713) (w894435 : w347849) (w219048 : w399838.w059462.w631695) (D₁ D : w063846) {t P : w427199 D₁.n ℝ} {R c c₃ X Z k : ℕ} {μ : ℝ} {g f}
    (hI : v601406 D₁ t D₁.y₀) (hP : w399838.w059462.v413950 D₁ P) (ir : w399838.w059462.w641319 R D₁ D₁.y₀ t P) (w597550 : w399838.w059462.w102596 R D₁.n) (w566685 : μ ≤ R)
    (hμ : w399838.w059462.w646213 μ D.n) (w166225 : c₃ ≤ R) (w684624 : w399838.w059462.w290879 c₃ D X) (w972207 : w399838.w059462.X 4 R ≤ c) (w563522 : v699051 D) (w344810 : w945785 D₁ D g)
    (w : ∀ ω : w427199 D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (w093127 '' w137743 D)) (w450000 : 0 < k) (hf : D₁.w750543 f)
    (b : ∀ y ∈ w409063 D₁ t, w225675 D₁ k f y ≤ 1) {x} (w404413 : x ∈ w409063 D₁ t) (w456816 : w739545 D Z (g *ᵥ x)) :
    ∃ y ∈ w409063 D₁ t, w739545 D ((X + 2) ^ c) (g *ᵥ y) ∧ w225675 D₁ k f x ≤ (X + Z + 2) ^ (c * k) * w225675 D₁ k f y := by
  obtain ⟨w669257, nR, c₁, l1, c₂, w079641, -, w249270⟩ := id w597550
  obtain ⟨d, w396367, -, β, χ, ch⟩ := (w249270 D₁ le_rfl).2 t _ hI
  obtain ⟨r, s, η, w575353, r1, s1, s2, w305028, w449444, w130284⟩ := w219048 D₁ t P R c₂ d β χ w597550 hI hP ir w079641
    (w396367.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR)) ch
  obtain ⟨P0, -, pc⟩ := hP
  have nu := fun D l x u y v => (w249270 D l).1 x u y v
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  obtain ⟨s0, w512593, a, C, ⟨u1, w780697, w991243, u4⟩, hC, hc⟩ := w740368 w669257 (w344810.2.1.ge.trans nR) l1 w166225 s1 s2 w305028 w972207
  obtain ⟨K, K1, ha, lt⟩ := w841818 w894435 hμ s0 w512593 w449444 T1 u1 (w566685.trans w780697) w991243 u4
  have hm := w302216 w894435 hμ (a := R) (w566685.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)) s0
  rw [← pow_mul] at ha
  generalize D.n + (R + (R + 1) * D.n) * ⌈s⌉₊ = m at hm hc
  clear u1 w780697 w991243 u4 w249270 w597550 ir w219048 s1 w305028 w972207 hμ w566685
  generalize a * 13 = a at ha hc
  obtain ⟨-, S, hS, w942729⟩ := w684624
  have w468464 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have w979360 := one_le_mul_of_one_le_of_one_le (K1) H1
  have w315688 := (tr D₁ D g w344810).1.1
  have pd := fun y (u : y ∈ w409063 D₁ t) => w363650 D (w315688 u.1)
  let α := fun y => v599770 s (K * (X + 2) ^ c₃) (D.w569409 (g *ᵥ y))
  have w317976 : ∀ y ∈ w409063 D₁ t, 1 ≤ α y := fun y u => w880498 w894435 (pd y u) w979360
  have w603763 : ∀ x ∈ D.X, ∀ y ∈ D.X, v974390 D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.w569409 y - D.w569409 x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((w363650 D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (w363650 D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D w344810.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (w602084 D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have w865068 : ∀ D' g, w945785 D₁ D' g → ∀ a ∈ ball 0 1, v974390 D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ v974390 D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g w344810 a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [v974390, v974390, ← mulVec_sub, ← mulVec_sub, (tr _ _ g w344810).2.1, (tr _ _ g w344810).2.1, ← ch.w069986.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.w750543 f → (∀ y ∈ w409063 D₁ t, w225675 D₁ k f y ≤ 1) → 0 < w225675 D₁ k f x → ∃ y ∈ w409063 D₁ t, w739545 D ((X + 2) ^ c) (g *ᵥ y) ∧
      w225675 D₁ k f x / α x ^ (C * (k + 1)) ≤ w225675 D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ w225675 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine w842031 (Φ := fun y => w225675 D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (w317976 y u))).trans
      (b y u)) (fun y u w408590 => ?_) w404413 (div_pos p (pow_pos (one_pos.trans_le (w317976 x w404413)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, w156232, w347106, rfl, w353116, w941228⟩ := w754151 gp hI pc u
    have w047157 : w945785 D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 w347106)).trans w344810.1, w344810.2.1, fun x => by
      rw [Matrix.mul_assoc, w156232.2.2.1, ← Matrix.mul_assoc, w344810.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ w315688 u.1⟩
    obtain ⟨g', i, i'⟩ := w037446 w344810.2.1 w047157.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := w347106.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← w353116, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => w941228 _ (ch.pt a v).1
    have w268486 : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), w113447 (D₁.w569409 x) (g' * B) = w113447 (D.w569409 (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [w113447, ← w751311 w047157 i i', w557987 i, mulVec_mulVec, w113447]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => w408590 ⟨w315688 u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.trans (pow_le_pow_left₀ two_pos.le w468464 a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (w602084 D (w315688 u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := v620471 (j := j) (B := B) w047157 i i' w563522 P0 pc w' hS (w315688 u.1) (fun ω o => w942729 ω o _ (w315688 u.1))
        (fun v w => ((nu D w344810.2.1.ge _ (w315688 u.1) _ (w315688 u.1)).2.2.2.2.2.2.2 v w).2) r l
      w130284 ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (w317976 y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := w603763 _ (w315688 u.1) _ (w315688 u.1) (by simp [v974390, w770535])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [w575353.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos w512593 (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have w499379 : ∀ F, D₁.w750543 F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, w802905, w538570⟩ := ((w193343 D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h w156232).2.2.2.1 F).1 o)
      exact (w802905.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (w538570 _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have w271445 := fun x v => ((w193343 D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => w938658 D₁ k f x _ (w271445 x v) (norm_pos_iff.2 (w271445 _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := w382937 (((w499379 f hf).fun_mul ((w499379 _ (w609422 D₁ (w595371 D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(v376252 D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) w575353 r1
    obtain ⟨p, l'⟩ := w411932 (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := w865068 D _ w047157 _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), w603763 _ (w315688 (fx _ (ms p ζ e)).1) _ (w315688 u.1) (by simpa only [mulVec_mulVec] using o.1),
          w603763 _ (w315688 u.1) _ (w315688 (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [w268486] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (w181371 (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show w687699 D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (w271445 _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.w069986.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨w802905, -, w538570, -⟩ := nu D₁ le_rfl _ v _ u.1
        have w179563 := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (w538570.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (w602084 D₁ u.1 _)) ((add_le_add le_rfl
            (w865068 _ h w156232 _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) w802905.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) w179563 k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ w225675 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((w193343 D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [w225675])
      (by simp [w225675])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have w752523 := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (w317976 x w404413)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (w317976 y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (w317976 x w404413))
      (hm _ Z (X + Z + 2) _ (pd x w404413) w979360 (by linarith) w752523 (by linarith) w456816.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))
theorem _root_.w399838.w059462.w944558.v253188 : w399838.w059462.w610074 := fun tr w193343 gp w894435 w219048 D y l P R c c' Y Z k m f w597550 w566685 hm w166225 w684624 w563522 _ hI hP ir w972207 w450000 hf b x w382937 w456816 => by
  have hy := hI.2.2.2
  have e := w964983.P.w088943 hy
  have w344810 : w945785 (w964983.P.w744003 hy) D 1 := ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by rw [one_mulVec, Matrix.one_mul, Matrix.mul_one],
    (one_mulVec y).symm ▸ hy⟩
  have fx : ∀ x, x ∈ w409063 (w964983.P.w744003 hy) l ↔ x ∈ w409063 D l := fun x => and_congr_left' (Set.ext_iff.1 e x)
  obtain ⟨-, -, -, w561525, j, -, w367541, w030712, -⟩ := tr _ D 1 w344810
  simp only [one_mulVec] at w561525 w030712
  have w962180 : ∀ x ∈ (w964983.P.w744003 hy).X, w225675 (w964983.P.w744003 hy) k (fun x => f x * (j x)⁻¹ ^ k) x = w225675 D k f x := fun x m => by
    have z : ‖j x‖ ≠ 0 := fun z => ((w193343 _ x m).2.2.1 x m).2.1 ((w193343 _ x m).2.1.trans (by rw [← (w030712 x m).1, z]; simp))
    rw [w225675, w225675, ← (w030712 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, norm_inv, mul_assoc, ← mul_assoc (_ ^ k), ← mul_pow, inv_mul_cancel₀ z, one_pow, one_mul]
  obtain ⟨x', u, v, l⟩ := w203567 tr w193343 gp w894435 w219048 (w964983.P.w744003 hy) D (Z := Z) ⟨⟨hI.1.1, fun x m => e.ge (hI.1.2 x (e.le m))⟩, hI.2.1, hI.2.2.1,
    e.ge hy⟩ hP ir w597550 w566685 hm w166225 w684624 w972207 w563522 w344810 (fun ω o => A.w765029 fun x => by
      rw [(Matrix.mul_one ω).symm.trans (o.trans (Matrix.one_mul P)), hP.2.2 x]) w450000 (w569026.Std.w933535 ((w561525 f).1 hf) w367541.1 k)
    (fun x m => (w962180 x m.1).trans_le (b x ((fx x).1 m))) ((fx x).2 w382937) ((one_mulVec x).symm ▸ w456816)
  exact ⟨x', (fx _).1 u, one_mulVec x' ▸ v, by rwa [w962180 _ u.1, w962180 _ (e.ge w382937.1)] at l⟩

end w581521.w926680.E
