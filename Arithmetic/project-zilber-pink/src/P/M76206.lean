import P.M43876
import P.M44484
import P.M99833
import P.M95536
import P.M76477
import P.M33808

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A
open W (w997872 v699051 w748115 w039537 v200799 Int)
open w964983 (w731612 v930430 w135607)
open w964983.P (w350410)
open N (v298013 w165337)
open Z.w384949 (w818455 w731153 w104969)

theorem w091202 {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : Int Y Set.univ k a b) :
    ∃ C : ℝ, ∀ y ∈ Y, ‖a y‖ ≤ C * ‖b y‖ ^ k := by
  obtain ⟨P, m, p, e⟩ := h
  let c := 1 + ∑ i ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  refine ⟨_ * c, fun y hy => (W.w941637.v485831 (Finset.range P.natDegree) id (fun i => MvPolynomial.eval (b y) (P.coeff i)) P.natDegree
    (c * ‖b y‖ ^ k) (a y) (by positivity) (fun _ => Finset.mem_range.1) (fun i hi => ?_) ?_).trans_eq (mul_assoc _ _ _).symm⟩
  · rw [MvPolynomial.eval_eq, mul_pow, ← pow_mul']
    refine (norm_sum_le_of_le _ (n := fun μ => ‖(P.coeff i).coeff μ‖ * ‖b y‖ ^ ((P.natDegree - i) * k)) fun μ t => ?_).trans ?_
    · rw [norm_mul, norm_prod, ← (p i).1 (MvPolynomial.mem_support_iff.1 t), Finsupp.weight_apply, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum]
      gcongr with j
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (b y) j) _
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖)
        (fun _ _ => by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)).trans
          (le_self_pow₀ c1 (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))) (by positivity)
  · rw [← e y hy, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm]; rfl
variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
theorem w744858 (a : D.w498032) (t : ℂ) (z : Fin a.m → ℂ) : a.w366591 (t • z) = t • a.w366591 z := by
  simp only [w063846.w498032.w366591, Finset.smul_sum, Pi.smul_apply, smul_assoc]
theorem w071954 (a : D.w498032) (z : Fin a.m → ℂ) : w385141 (fun t => D.e2 (a.w366591 ((t : ℂ) • z))) (ad D.L ℂ (a.w366591 z)) :=
  ⟨by simp [w744858, w964983.Y.w043041, -zero_smul, zero_smul ℂ (a.w366591 z)], fun s t => by simp only [ofReal_add, add_smul, w972975], fun l => by
    convert (((hasDerivAt_id (0 : ℝ)).smul_const (l (ad D.L ℂ (a.w366591 z)))).const_add (l 1)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      (l ((2 : ℂ)⁻¹ • ad D.L ℂ (a.w366591 z) ^ 2))) using 1
    · funext t
      dsimp only
      rw [w744858, w063846.e2, w758509, coe_smul, smul_pow, smul_comm, map_add, map_add, map_smul, map_smul]; rfl
    · simp⟩
abbrev w459656 (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : w508236 D.n := (⊤ : w508236 H.n).map φ.mulVecLin
variable (s' : v699051 H) (s : v699051 D) (b : w748115 H D φ N X)
include s' s b
theorem w898133 : D.w496948 (w459656 φ) (w343542 φ *ᵥ H.y₀) ∧ D.v460018 (w459656 φ) (w343542 φ *ᵥ H.y₀) = (w343542 φ).mulVec '' H.X := by
  obtain ⟨h, e, -⟩ := w914547 s' s b
  refine ⟨w115923 ⟨b.2.2.2.1 _ w350410, by rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩; exact ⟨_, trivial, (w555077 (b.2.2.1 u).symm v).symm⟩,
    w211200 φ ▸ ⟨_, w889875, rfl⟩⟩, Set.ext fun x => ⟨fun ⟨m, k⟩ => ?_, ?_⟩⟩
  · obtain ⟨v, -, k⟩ := (w211200 φ).le k
    obtain rfl : w343542 φ *ᵥ (v + H.y₀) = x := (mulVec_add _ _ _).trans (add_eq_of_eq_sub k)
    exact ⟨_, h.v037707 (by positivity) (by rwa [add_zero]), rfl⟩
  · rintro ⟨y, m, rfl⟩
    exact ⟨b.2.2.2.1 y m, w211200 φ ▸ ⟨y - H.y₀, w889875, map_sub _ _ _⟩⟩
theorem w058865 {Z : w295602 H.n ℂ} {x y : w295602 H.n ℝ} (m : y ∈ H.X) : D.w062698 ((w343542 φ).map ofReal *ᵥ Z) (w343542 φ *ᵥ x) (w343542 φ *ᵥ y) ↔ H.w062698 Z x y := by
  have h := (w914547 s' s b).1
  simpa only [add_zero, w165337, w063846.w062698] using h.v159054 (x := x) (h.e2 Z) (by rw [w836294, map_zero, mulVec_zero]) m
theorem pull (sl : w964983.w067304) (a : D.w498032) (n : ∀ j, w684624 (a.N j) ∈ w459656 φ) : ∃ (a' : H.w498032) (ζ : (Fin a.m → ℂ) → Fin a'.m → ℂ),
    ∀ z, (w343542 φ).map ofReal *ᵥ a'.w366591 (ζ z) = a.w366591 z ∧ ((∀ j, 0 ≤ (z j).im) → ∀ j, 0 ≤ (ζ z j).im) := by
  choose v _ w573381 using n
  obtain ⟨d, d0, hd⟩ := w018580 (of v)
  choose n hn using fun i j => Subring.mem_bot.1 (hd i j)
  obtain ⟨ψ, l⟩ := w978337 b.2.1
  have e : ∀ j, φ *ᵥ w684624 (n j) = w684624 ((d : ℤ) • a.N j) := fun j => by
    rw [show w684624 (n j) = (d : ℚ) • v j from funext (hn j), mulVec_smul, show φ *ᵥ v j = _ from w573381 j]
    exact funext fun i => by simp [w684624]
  let f := fun k => (Int.castRingHom ℚ).mapMatrix (m := Fin k)
  have w : ∀ j, f _ ((d : ℤ) • ad D.L ℤ (a.N j)) * φ = φ * f _ (ad H.L ℤ (n j)) := fun j => by
    rw [← w758509, ← w964983.Y.w902578, ← w964983.Y.w902578]
    exact (congrArg (ad D.L ℚ · * φ) (e j)).symm.trans (b.2.2.1 _).symm
  have cm : ∀ k (A : w427199 k ℤ) x, w684624 (A *ᵥ x) = f k A *ᵥ w684624 x := fun k A x => funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) A x i
  have w617143 : ∀ z : Fin a.m → ℂ, (w343542 φ).map ofReal *ᵥ (∑ j, z j • fun i => (n j i : ℂ)) = a.w366591 ((d : ℂ) • z) := fun z => by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, show (fun i => (n j i : ℂ)) = v337716 (w729349 (w684624 (n j))) from funext fun i => by simp [v337716, w729349, w684624], ← w801708, w506176, e]
    exact funext fun i => by simp [v337716, w729349, w684624, mul_left_comm, mul_assoc]
  refine ⟨⟨a.m, n, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, Fintype.linearIndependent_iff.2 fun g t j => ?_, fun i j k => ⟨?_, ?_⟩,
    fun z p x m => ?_, ⟨0, fun _ _ _ => False.elim⟩⟩, fun z => (d : ℂ)⁻¹ • z, fun z => ⟨(w617143 _).trans (by
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 d0.ne')]), fun p j => by simpa using mul_nonneg (by positivity) (p j)⟩⟩
  · have := w617143 fun j => g j
    rw [show ∑ j, _ = (0 : w295602 H.n ℂ) from funext fun i => by simpa using congrArg (Int.cast : ℤ → ℂ) (congrFun t i), mulVec_zero,
      w744858, eq_comm, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 d0.ne')] at this
    exact Fintype.linearIndependent_iff.1 a.ind g (funext fun i => Int.cast_injective (α := ℂ) (by
      simpa [w063846.w498032.w366591] using congrFun this i)) j
  · have := w555077 (w i) (w684624 (n j))
    rw [e, ← cm, ← cm, smul_mulVec, mulVec_smul, (a.w067924 i j k).1] at this
    replace this := congrArg (ψ *ᵥ ·) this
    simp only [mulVec_mulVec, l, one_mulVec, smul_zero, show w684624 (0 : w295602 D.n ℤ) = 0 from funext fun _ => Int.cast_zero,
      mulVec_zero] at this
    exact funext fun i => Int.cast_eq_zero.1 (congrFun this.symm i)
  · have := congrArg (ψ * ·) (w206999 (w206999 (w i) (w j)) (w k))
    simp only [← map_mul, smul_mul_smul_comm, (a.w067924 i j k).2, smul_zero, map_zero, ← Matrix.mul_assoc, l, Matrix.mul_zero,
      Matrix.zero_mul, one_mul] at this
    exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun₂ this.symm i j)
  · obtain ⟨y, t⟩ := a.pos ((d : ℂ) • z) (fun j => by simpa using mul_nonneg d.cast_nonneg (p j)) _ (b.2.2.2.1 x m)
    obtain ⟨-, -, -, -, k, -⟩ := sl D a _ _ (w898133 s' s b).1 fun j => ⟨v j, trivial, w573381 j⟩
    obtain ⟨y, m', rfl⟩ := (w898133 s' s b).2.le (k _ _ y ((w898133 s' s b).2.ge ⟨x, m, rfl⟩) t)
    exact ⟨y, (w058865 s' s b m').1 (by rw [w617143]; exact t)⟩
theorem v537254 (cn : w731612) (k : w738794) (w857745 : w260610) : ∃ u ∈ H.w414667, (fun y => (u y)⁻¹) ∈ H.w414667 ∧ ∀ x ∈ H.X, u x ≠ 0 ∧
    (∀ γ ∈ D.w499190 3, ∀ γ', w323984 H.L H.y₀ γ' → w277309 γ * φ = φ * w277309 γ' → v089970 γ (w343542 φ *ᵥ x) = w343542 φ *ᵥ v089970 γ' x ∧
      u (v089970 γ' x) * D.w825404 (v930430 D γ) (w343542 φ *ᵥ x) = H.w825404 (v930430 H γ') x ^ (D.n / H.n) * u x) ∧ ∀ (a : D.w498032) (a' : H.w498032) z z' y,
      (w343542 φ).map ofReal *ᵥ a'.w366591 z' = a.w366591 z → (∀ j, 0 ≤ (z' j).im) → H.w062698 (a'.w366591 z') x y →
        u y * D.w825404 (D.e2 (a.w366591 z)) (w343542 φ *ᵥ x) = H.w825404 (H.e2 (a'.w366591 z')) x ^ (D.n / H.n) * u x := by
  obtain ⟨h, -, un⟩ := w914547 s' s b
  obtain ⟨u, u1, w780697, w991243⟩ := w101469 h cn k
  have w085426 : ((1 : ℕ) : ℝ) * (D.n / H.n : ℕ) = (D.n / H.n : ℕ) := by simp
  refine ⟨u, u1, w780697, fun x m => ⟨(w991243 x m).1, fun γ g γ' g' e => ?_, fun a a' z z' y e p t => ?_⟩⟩
  · have a := ((w229411 D 3).1 γ).1 g
    have i : w656176 ℝ γ * w343542 φ = w343542 φ * w656176 ℝ γ' := by rw [← w555943, ← w555943, ← w932100, e, w932100]
    obtain ⟨G, l⟩ := h.w744003.lift cn rfl w085426 (v105279 w857745 s' b.2.1 b.2.2.1 g e fun _ => w964983.Y.w285406 g')
    obtain ⟨G', l'⟩ := (w695041 (w239370 w428869)).lift (a := 1) (b := 1) cn (by simp) (by simp)
      (v105279 (φ := 1) w857745 s (by simp) (by simp) g (by simp) fun _ => w964983.Y.w285406 a.1)
    obtain rfl : G' = w656176 ℝ γ := by simpa using l'.w507647.1
    obtain rfl : G = w656176 ℝ γ := sub_eq_zero.1 (un _ (fun T t => w665977 (l.cm T t) (l'.cm T t)) (by
      rw [Matrix.sub_mul, i]; exact sub_eq_zero.2 l.w507647.1))
    have c := (w991243 x m).2.2 _ (v089970 γ' x) (w731153 l'.w425014.1.1) (w678249 ⟨i, mulVec_zero _⟩ x ▸ w104969 l'.w425014.1 (h.mem x m))
    rw [w636683, w636683, ← add_zero (w343542 φ *ᵥ x), c, add_zero]
    exact ⟨w555077 i x, congrArg (· * _) ((pow_one _).symm.trans (add_zero (w343542 φ *ᵥ x) ▸ l.j x m :))⟩
  · have r : ∀ (t : ℂ) y, H.w062698 (a'.w366591 (t • z')) x y → w165337 D (D.e2 (a.w366591 (t • z))) (w343542 φ *ᵥ x + 0) (w343542 φ *ᵥ y + 0) := fun t y k => by
      rw [add_zero, add_zero, w744858, ← e, ← mulVec_smul, ← w744858]; exact (w058865 s' s b k.1).2 k
    have := h.w744003.v239065 cn rfl w085426 (G := fun t => D.e2 (a.w366591 ((t : ℂ) • z))) (e ▸ w071954 a z :) (w071954 a' z') m fun t t0 =>
      ⟨w964983.Y.w038680 (D := D) w337615 a _, w964983.Y.w038680 w337615 a' _, (a'.pos ((t : ℂ) • z') (fun j => by
        simpa using mul_nonneg t0.1 (p j)) x m).imp fun y k => ⟨k, (w964983.P.w088943 _).ge (r _ y k).1, (r _ y k).2⟩⟩
    have c := (w991243 x m).2.2 _ y (w964983.Y.w038680 w337615 a _) (r 1 y ((one_smul ℂ z').symm ▸ t))
    rw [ofReal_one, pow_one] at this
    simpa only [one_smul, add_zero] using c.trans (congrArg (· * _) this)
omit s' s b in
theorem w765008 (cn : w731612) (k : w738794) (w857745 : w260610) (red : w883958) (w665339 : F.w194522) (w092225 : w964983.w388141) (bp : w964983.w412839) (sl : w964983.w067304) (w541791 : w964983.w383603)
    (fg : w541723) (w518440 : w672565) (D H : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : v699051 D) (s' : v699051 H) (b : w748115 H D φ N X) :
    ∃ j : w295602 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ H.w750543 j ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.w499190 M', ∃ γ ∈ D.w499190 M, w277309 γ * φ = φ * w277309 γ') →
      D.w387038 M w f → H.w387038 M' (D.n / H.n * w) fun y => j y ^ w * f (w039537 φ y)) ∧ ∀ M w r (z : w295602 D.n ℝ → Fin r → ℂ) Δ M' k f,
        v200799 D M w z Δ → 0 < M' → H.w387038 M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (w039537 φ y) := by
  obtain ⟨h, e0, -⟩ := w914547 s' s b
  obtain ⟨u, u1, ⟨-, w854751, w144888, w780697⟩, w991243⟩ := v537254 s' s b cn k w857745
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.w499190 M' → γ ∈ D.w499190 M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.w387038 M w f → ∀ γ ∈ D.w499190 M, ∀ M', ∀ γ' ∈ H.w499190 M', w277309 γ * φ = φ * w277309 γ' → ∀ y ∈ H.X,
      u (v089970 γ' y) ^ w * f (w343542 φ *ᵥ v089970 γ' y) = H.w825404 (v930430 H γ') y ^ (e * w) * (u y ^ w * f (w343542 φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (w991243 y m).2.1 γ (lm d g) γ' (((w229411 H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (w343542 φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have w357546 : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.w499190 M', ∃ γ ∈ D.w499190 M, w277309 γ * φ = φ * w277309 γ') → D.w387038 M w f →
      H.w387038 M' (e * w) fun y => u y ^ w * f (w039537 φ y) := fun M M' w f d l a => ⟨w964983.P.w887782 ((w964983.P.w902096 H).mul_mem (pow_mem u1 w)
        (h.w414667 k a.1)) fun y _ => by simp [w039537, w343542], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (w991243 y m).1, u1.1, w357546, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, w064955, w654583, w579066, -⟩ := E.pos
  obtain ⟨c, w518440⟩ := w518440 D.n
  obtain ⟨q, q0, -, w518440⟩ := w518440 D H φ (N + X + (w825663 H.L ℤ).det.natAbs) le_rfl s s' ⟨w708367.w278755 b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (w682902.w441847 (mul_pos w064955 q0) (w654583.mul_right q)) (mul_pos e0 w579066) (fun i => w725121.w484330.2 (w357546 M _ w _ w654583
    (fun γ' g => (w518440 M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.w357546 i))) fun k f F => ?_).2 _ _ k f
      (w682902.w441847 (mul_pos three_pos M0) (dvd_mul_right _ _)) (w725121.w484330.2 (w632733.K.w414554 F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := v625225 s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := w898133 s' s b
  obtain ⟨𝒞, f1, f2, w207706⟩ := w964983.Y.w183640 red w665339 cn w092225 bp D (M * K) _ _ (mul_pos w064955 K0) n
  rw [ws] at f2 w207706
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, w343542 φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (w343542 φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, w450000, w979360, ε, ε0, G2⟩ := w207706 a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((w343542 φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (w343542 φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.w115587.1
    have c2 : (w343542 φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, w512593, O, -, w254642, -, w130405⟩ := w541791 H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := w130405 _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((w172982 H).1 _ w350410).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) w254642))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := w091202 (E.int _ k₀ _ (mul_pos w064955 K0) (w632733.K.w638585 w979360 w))
    refine ⟨|T| * ((|w854751| * (1 + |R|) ^ w144888) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, w838305, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have w069996 := (w058865 s' s b m).1 (p1 ▸ tr :)
    have w747348 := G2 _ x1 _ _ i0 tr
    have w583709 := congrArg norm ((div_eq_iff (w991243 x w838305).1).2 ((w991243 x w838305).2.2 a a' _ _ y p1 (p2 i0) w069996))
    have w462446 : ‖(u x)⁻¹‖ ≤ |w854751| * (1 + |R|) ^ w144888 := (w780697 x w838305).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have w810668 := hC _ tr.1
    rw [← t2 x w838305 (w254642 ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 w512593).trans_le (p2 i0 j)) w069996, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← w583709, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have w847787 := norm_nonneg (D.w825404 (D.e2 (a.w366591 fun j => I * t j)) (w343542 φ *ᵥ x))
    generalize ‖D.w825404 _ _‖ = J at w747348 w847787 ⊢
    have w623347 : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (w343542 φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ w450000.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) w450000.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) w747348 w).trans ((norm_pow _ _).ge.trans (w810668.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [w810138.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left w623347 (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) w462446 w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((w229411 H 3).1 _).1 g').1
  have := (hC a ha _ (w964983.Y.w285406 i m) (((w991243 y m).2.1 γ (lm (w654583.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.w825404 (v930430 H γ') y ^ (e * w) • u y ^ w • z (w343542 φ *ᵥ y) from funext fun j =>
    law M w _ w654583 (E.w357546 j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (w964983.P.w733844 cn i m).1)) k)
omit s' s b
variable (cn : w731612) (k : w738794) (w857745 : w260610) (red : w883958) (w665339 : F.w194522) (w092225 : w964983.w388141) (bp : w964983.w412839) (sl : w964983.w067304) (w541791 : w964983.w383603)
  (fg : w541723) (w518440 : w672565)
include cn k w857745 red w665339 w092225 bp sl w541791 fg w518440
theorem w130493 : w818260 := fun D H φ N X s s' b => (w765008 cn k w857745 red w665339 w092225 bp sl w541791 fg w518440 D H φ N X s s' b).imp fun _ => And.right
theorem w877883 : w557881 := fun n => (w518440 n).imp fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, w087246, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, w630743, w367541, w030712, w437510⟩ := w765008 cn k w857745 red w665339 w092225 bp sl w541791 fg w518440 D H φ N N s s' b
  exact ⟨q, j, q0, w087246, w367541, w630743, fun M w f F => w030712 _ _ w f (dvd_mul_right 3 M) (t M) (w632733.K.w414554 F (dvd_mul_left _ _)), w437510⟩
end w581521.w569026.w544176
