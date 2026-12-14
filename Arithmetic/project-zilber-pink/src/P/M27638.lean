import P.M70892

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open w933418 (v088177)
open v783488.w851393 (w959996 w366738 w736555 w617225 w243478 w843047)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n N N' N'' : ℕ} {c : v405338 μ n} {y : w295602 D.n ℝ} {A B R : Type} [CommRing A] [CommRing B]
  [CommRing R]

theorem w009302 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') R)
    (Q : MvPolynomial (Fin N) A) : w582664 φ' h (w582664 φ g Q) = w582664 (φ'.comp φ) (g.map φ' * h) Q := by
  refine (MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom _ _) _ _ Q).trans (congrArg₂ (MvPolynomial.eval₂ · · Q)
    (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ _) ?_)
  rw [w101144, Matrix.map_mul, ← mulVec_mulVec]
  exact congrArg₂ _ (Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_C _ _ _) (funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
theorem w159461 (φ : A →+* B) (Q : MvPolynomial (Fin N) A) : w582664 φ 1 Q = MvPolynomial.map φ Q := by
  rw [w582664, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, MvPolynomial.map_eq_eval₂Hom_C_comp]; rfl
theorem w388901 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    MvPolynomial.map φ' (w582664 φ g Q) = w582664 (φ'.comp φ) (g.map φ') Q := by rw [← w159461, w009302, Matrix.mul_one]
theorem w759329 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') B) (Q : MvPolynomial (Fin N) A) :
    w582664 φ (g * h) Q = w582664 (.id B) h (w582664 φ g Q) := (w009302 φ (.id B) g h Q).symm
theorem w092143 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    w582664 (.id B) g (MvPolynomial.map φ Q) = w582664 φ g Q := by rw [← w159461, ← w759329, Matrix.one_mul]
theorem w335814 {m : ℕ} {S : Matrix (Fin N) (Fin m) ℂ} {T : Matrix (Fin N') (Fin m) ℂ} (h : ∀ x, S *ᵥ x = 0 ↔ T *ᵥ x = 0) :
    S.rank = T.rank := add_right_cancel (S.mulVecLin.finrank_range_add_finrank_ker.trans
  ((Submodule.ext h : LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin) ▸ T.mulVecLin.finrank_range_add_finrank_ker.symm))
theorem w055653 {E : Matrix (Fin N) (Fin D.n) ℂ} {X : Matrix (Fin D.n) (Fin N) ℂ} {S : Matrix (Fin N') (Fin D.n) ℂ} (e : E * X = 1)
    (h : ∀ x, E *ᵥ x = 0 → S *ᵥ x = 0) : S * X * E = S := ext_iff_mulVec.2 fun x => by
  rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]
  exact h _ (by rw [mulVec_sub, mulVec_mulVec, e, one_mulVec, sub_self])
theorem v745273 {F : Type} [CommRing F] {m : ℕ} {ι : Type} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (e : E * X = 1)
    {S T : Matrix ι (Fin N) F} (h : S * E = T * E) : S = T := by
  simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using congrArg (· * X) h
theorem w655295 {a b : w427199 N B} (h : IsUnit (a * b)) : IsUnit a :=
  (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (det_mul a b ▸ (isUnit_iff_isUnit_det _).1 h))
theorem w433055 (hy : y ∈ D.X) {s : ℂ} (hs : s * s = -1) {q : w295602 D.n ℂ} (e : D.w046811 y *ᵥ q = s • q) : ad D.L ℂ q ^ 3 = 0 :=
  ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact v783488.w851393.w850106 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) hs (v783488.w851393.w778835 (w959996 hy)) (v783488.w851393.shift e) x

section
variable {P : w544874 A N n} {φ : A →+* μ.M} {𝓔 : Matrix (Fin N) (Fin D.n) μ.M} (ok : P.v364617) (re : Real c P φ 𝓔)
include ok re
theorem w956104 (U : AddSubmonoid (w295602 D.n μ.M)) (s : ∀ a, ∀ r ∈ U, φ a • r ∈ U) (h : ∀ w b, c.row w b ∈ U) (i : Fin N) :
    𝓔 i ∈ U := by
  obtain ⟨k, z, r, e⟩ := Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  choose w b p using fun j => (r j).2
  refine (congrArg (· ∈ U) ?_).mp (U.sum_mem (t := univ) fun j _ => s (z j) _ (h (w j) (b j)))
  simp only [← w474364 re, ← smul_vecMul, ← sum_vecMul]
  refine (congrArg (· ᵥ* 𝓔) (funext fun l => ?_)).trans (single_one_vecMul i 𝓔)
  simpa [p, Pi.single_apply, apply_ite φ] using congrArg φ (congrFun e l)
theorem w377566 {u v : w295602 D.n μ.M} (h : ∀ w b, c.row w b ⬝ᵥ u = c.row w b ⬝ᵥ v) : 𝓔 *ᵥ u = 𝓔 *ᵥ v := funext fun i =>
  w956104 ok re ⟨⟨{r | r ⬝ᵥ u = r ⬝ᵥ v}, fun a b => by simp only [Set.mem_setOf_eq, add_dotProduct] at *; rw [a, b]⟩, by simp⟩
    (fun _ _ a => (smul_dotProduct _ _ _).trans ((congrArg _ a).trans (smul_dotProduct _ _ _).symm)) h i
theorem w497929 {Y : Matrix (Fin D.n) (Fin N) μ.M} (e : 𝓔 * Y = 1) : (∀ b, c.row [] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = 0) ∧
    ∀ i b, c.row [i] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = if i = b then -1 else 0 := by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  simp only [← w474364 re, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec, ← φ.map_dotProduct, ok.w076561]
  refine ⟨fun b => ?_, fun i b => by split_ifs <;> simp⟩
  have a := congrArg (· *ᵥ Y *ᵥ (φ ∘ P.h)) (re.lie.2 (Y *ᵥ (φ ∘ P.h)))
  simp only [← mulVec_mulVec, show ∀ x, ad D.L μ.M x *ᵥ x = 0 from fun x => funext fun k =>
    CharZero.eq_neg_self_iff.1 (congrFun (w605519 x x) k), mulVec_zero] at a
  have g := congrArg (fun M => φ ∘ (M *ᵥ P.h)) ok.w779923.2
  simp only [mulVec_mulVec _ 𝓔, e, one_mulVec, w544874.ad] at a
  simp only [← mulVec_mulVec, w101144 φ P.l (_ *ᵥ _), w101144 φ (v654344 _ _), w100215, ← a, mulVec_zero, neg_mulVec] at g
  exact neg_eq_zero.1 ((map_neg φ _).symm.trans (congrFun g b).symm)
end
theorem lift (hy : y ∈ D.X) {ι κ : Type} {S : Matrix ι κ μ.M} {S'} (h : w445168 μ y S S') {ε : μ.O y →ₐ[ℂ] ℂ} (e : ∀ a, ε a = μ.val y a) :
    ∃ S₁ : Matrix ι κ (μ.O y), S₁.map (μ.O y).val.toRingHom = S ∧ S₁.map ε.toRingHom = S' :=
  ⟨of fun i j => ⟨_, (h i j).1⟩, rfl, Matrix.ext fun i j => (e _).trans (h i j).2⟩

theorem w405855 (ch : w581521.N.w722121) (w109143 : w581521.N.w781405) (w636601 : w078078) : w640954 :=
    fun D s l H ν 𝒬 E₀ sh ⟨_, ⟨rk, w702372, w450000, w575353, _⟩, w586492⟩ K μ c A _ P φ 𝓔 y ε ok re r v => by
  have hy := r.1
  obtain ⟨⟨w315330, w136914⟩, -, w514551⟩ := sh.inv
  replace w136914 := fun g => (w136914 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 w315330.factorial_ne_zero)⟩ g).1
  rw [← sh.w739279.1] at w136914 w514551
  have o : ∀ i k, 𝓔 i k ∈ μ.O y := w956104 ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩, fun _ => zero_mem _⟩
    (fun a _ b k => mul_mem (v a).1 (b k)) (w616247 r)
  have ev : w445168 μ y 𝓔 (𝓔.map (μ.val y)) := fun i k => ⟨o i k, rfl⟩
  refine ⟨o, ?_⟩
  generalize 𝓔.map (μ.val y) = V at ev
  have mv := fun (z : w295602 D.n ℂ) i => w820043.v580090 hy (ev i) fun k => w820043.const hy (z k)
  have lm : ∀ z, V * ad D.L ℂ z = P.ad ε (V *ᵥ z) * V := fun z => Matrix.ext fun i j =>
    (ev.mul hy (w445168.ad hy fun k => w820043.const hy (z k)) i j).2.symm.trans ((congrArg (fun M => μ.val y (M i j)) (re.lie.2 _)).trans
      ((w445168.v654344 hy (fun _ _ _ => v _) (mv z)).mul hy ev i j).2)
  have w723876 : ∀ w b, μ.val y ∘ c.row w b = (ε ∘ P.w324956 w b) ᵥ* V := fun w b => w474364 re w b ▸ funext fun k =>
    (w820043.v580090 hy (fun i => v _) fun i => ev i k).2
  have w806917 : ∀ x, V *ᵥ x = 0 ↔ w176945 D x := fun x => ⟨fun h => (((w636601 D K μ _ c).2 y r).1 x).2.2.1 fun w b _ => by
    rw [w723876, ← dotProduct_mulVec, h, dotProduct_zero], fun h => funext fun i => (mv x i).2.symm.trans ((congrArg _ (congrFun
      ((w377566 ok re fun w b => ((w636601 D K μ _ c).1 x h w b).trans (dotProduct_zero _).symm).trans (mulVec_zero _)) i)).trans
        (w820043.v665726 hy).2)⟩
  obtain ⟨Y, hY⟩ := v453422 ((w335814 fun x => (w806917 x).trans (w450000 x).symm).trans rk)
  obtain ⟨X, hX⟩ := v453422 rk
  obtain ⟨w043384, hM⟩ := v453422 re.lie.1
  have w957165 : ∀ w b z, w820043 μ y (c.row w b ⬝ᵥ w043384 *ᵥ (φ ∘ P.h)) z → (μ.val y ∘ c.row w b) ⬝ᵥ Y *ᵥ (ε ∘ P.h) = z := fun w b z e => by
    rw [← w474364 re, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec] at e
    rw [w723876, ← dotProduct_mulVec, mulVec_mulVec, hY, one_mulVec]
    exact (w820043.v580090 hy (fun i => v _) fun i => v _).2.symm.trans e.2
  obtain ⟨p, p1, -, -, -, w682313⟩ := w167635 w109143 w636601 r (fun b => w957165 _ _ _ ((w497929 ok re hM).1 b ▸ w820043.v665726 hy)) fun i b => w957165 _ _ _ (by
    rw [(w497929 ok re hM).2]; split_ifs; exacts [(w820043.v122109 hy).v480196 hy, w820043.v665726 hy])
  rw [← w806917, mulVec_sub, mulVec_mulVec, hY, one_mulVec, sub_eq_zero] at w682313
  have w597002 := w964983.P.w171605 ch w109143 hy
  have w944199 : V * X * E₀ = V := w055653 hX fun x h => (w806917 x).2 ((w450000 x).1 h)
  refine ⟨?_, fun g gi => ?_⟩
  · have ex : ∀ Z, ad D.L ℂ Z ^ 3 = 0 → Lie.w100606 s.L (E₀ *ᵥ Z) * E₀ = E₀ * D.e2 Z ∧ Lie.w100606 s.L (E₀ *ᵥ Z) ∈ w476069.G H ⊤ ⊤ := fun Z z =>
      ⟨by simp only [Lie.w100606, w063846.e2, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, sq, ← Matrix.mul_assoc E₀, w702372, Matrix.mul_assoc (ad s.L ℂ _)], w514551 _ (v745273 hX (by
          simpa only [pow_three, ← Matrix.mul_assoc E₀, w702372, Matrix.mul_assoc (ad s.L ℂ _), Matrix.mul_zero, Matrix.zero_mul]
            using congrArg (E₀ * ·) z))⟩
    have t := (w964983.P.w667821 ch w109143 hy).2.1.2
    have e1 : D.w046811 D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y := (((ch D).1 _ w964983.P.w350410).2 y hy).1 ▸ w736555 D.mem _
    obtain ⟨q, w087246, w105579⟩ : ∃ q, D.w046811 y *ᵥ q = I • q ∧ w964983.P.E D y *ᵥ (-I • v337716 D.y₀) = -I • v337716 y + p - q :=
      ⟨p - I • (v337716 y - w964983.P.E D y *ᵥ v337716 D.y₀), by rw [mulVec_sub, p1, mulVec_smul, ← t, w366738 (w959996 hy), smul_sub I p],
        by rw [mulVec_smul]; module⟩
    obtain ⟨a1, a2⟩ := ex (-D.co D.y₀ y) (w433055 w964983.P.w350410 v783488.w851393.w096610 (by rw [mulVec_neg, e1, smul_neg]))
    obtain ⟨w747348, w583709⟩ := ex q (w433055 hy I_mul_I w087246)
    have m := mul_mem a2 w583709
    have z : (Lie.w100606 s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.w100606 s.L (E₀ *ᵥ q) * E₀) *ᵥ (-I • v337716 y + p) = E₀ *ᵥ (-I • v337716 D.y₀) := by
      have z0 : ∀ u, D.w046811 y *ᵥ u = I • u → ad D.L ℂ q *ᵥ u = 0 := fun u e => by
        rw [← w617225 e, mulVec_mulVec, w964983.P.w085426 hy w087246, zero_mulVec]
      have w617143 : ad D.L ℂ q *ᵥ (-I • v337716 y + p) = -q := by
        rw [mulVec_add, z0 p p1, add_zero, mulVec_smul, w605519, show ad D.L ℂ (v337716 y) *ᵥ q = _ from w087246, neg_smul_neg, smul_smul,
          I_mul_I, neg_one_smul]
      rw [Matrix.mul_assoc, w747348, ← Matrix.mul_assoc, a1, ← mulVec_mulVec, ← mulVec_mulVec, show D.e2 q *ᵥ _ = _ from Eq.trans (by
        rw [w063846.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w617143, mulVec_neg, z0 q w087246, neg_zero,
          smul_zero, add_zero, sub_eq_add_neg]) w105579.symm, mulVec_mulVec _ (D.e2 _), v783488.w851393.w116488 D.mem e1, one_mulVec]
    generalize Lie.w100606 s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.w100606 s.L (E₀ *ᵥ q) = k at m z
    obtain ⟨u, w265582⟩ := ((w136914 k).1 m).1
    have w991681 : k * E₀ * Y * V = k * E₀ := w055653 hY fun x h => by rw [← mulVec_mulVec, (w450000 x).2 ((w806917 x).1 h), mulVec_zero]
    have w553964 : ∀ x, k * E₀ * Y * P.ad ε (V *ᵥ x) = ad s.L ℂ ((k * E₀) *ᵥ x) * (k * E₀ * Y) := fun x => v745273 hY (by
      rw [Matrix.mul_assoc _ _ V, ← lm, ← Matrix.mul_assoc, Matrix.mul_assoc (ad _ _ _), w991681, Matrix.mul_assoc, w702372,
        ← Matrix.mul_assoc, w265582, mulVec_mulVec, Matrix.mul_assoc])
    refine ⟨k * E₀ * Y, k, m, ⟨w655295 (b := V * X) (by
      rwa [← Matrix.mul_assoc, w991681, Matrix.mul_assoc, hX, mul_one]), fun x => ?_, ?_⟩, w991681⟩
    · simpa only [mulVec_mulVec, hY, one_mulVec] using w553964 (Y *ᵥ x)
    · rw [w682313, w553964, z, v745273 hX ((w702372 _).symm.trans (((congrArg _ (w758509 _ _))).trans w586492))]
  have u := (isUnit_iff_isUnit_det _).1 gi.1
  have lE : ∀ x, g * V * ad D.L ℂ x = ad s.L ℂ ((g * V) *ᵥ x) * (g * V) := fun x => by
    rw [Matrix.mul_assoc, lm, ← Matrix.mul_assoc, gi.2.1, mulVec_mulVec, Matrix.mul_assoc]
  have w012955 : ∀ x, (g * V) *ᵥ x = 0 ↔ w176945 D x := fun x => by
    rw [← w806917, ← mulVec_mulVec]; exact ⟨eq_zero_of_mulVec_eq_zero u.ne_zero, fun h => by rw [h, mulVec_zero]⟩
  have w269027 := lE (-I • v337716 y + p)
  rw [← mulVec_mulVec, ← w682313, w630098 gi] at w269027
  have w679729 : g * V * (Y * g⁻¹) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hY, one_mul, mul_nonsing_inv _ u]
  have w417174 : g * V * X * E₀ = g * V := by rw [Matrix.mul_assoc g, Matrix.mul_assoc g, w944199]
  refine ⟨?_, fun t => ?_⟩
  · generalize g * V = E at lE w012955 w269027 w679729
    have w460362 : ∀ (E : Matrix (Fin s.N) (Fin D.n) ℂ) y, y ∈ D.X → (∀ x, E *ᵥ x = 0 ↔ w176945 D x) → (E * D.v132842 y).rank = (D.v132842 y).rank :=
      fun E y m k => w335814 fun x => by
        rw [← mulVec_mulVec, k]
        exact ⟨fun h => (smul_eq_zero_iff_right I_ne_zero).1 ((w366738 (w959996 m) x).symm.trans (h y m)),
          fun h => h ▸ fun _ _ => mulVec_zero _⟩
    have w454046 : ∀ a x, E a ⬝ᵥ ad D.L ℂ (-I • v337716 y + p) *ᵥ x = (((s.w a : ℕ) : ℂ) - 1) * (E a ⬝ᵥ x) := fun a x =>
      (congrFun (mulVec_mulVec x E _) a).trans (by rw [w269027, ← mulVec_mulVec, w454723, mulVec_diagonal]; rfl)
    have w187560 : ∀ a x, s.w a ≠ 2 → D.w046811 y *ᵥ x = I • x → E a ⬝ᵥ x = 0 := fun a x h e => w369883 (s := s) (two_ne_zero.isUnit)
      (Fin.lt_last_iff_ne_last.2 h) (by
        have := w454046 a x
        rw [w512220, add_mulVec, ← w617225 e, mulVec_mulVec _ (ad _ _ p), w964983.P.w085426 hy p1, zero_mulVec, add_zero, w617225 e, w758509,
          smul_mulVec, show ad D.L ℂ (v337716 y) *ᵥ x = _ from e, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
        rw [Fin.val_last, Nat.cast_two]; linear_combination this)
    refine ⟨w962307 w679729, lE, w012955, ?_, fun a => ⟨fun h => dotProduct_eq_zero _ fun x => by
      rw [← dotProduct_mulVec, w187560 a _ h (w366738 (w959996 hy) x)], fun h => dotProduct_eq _ _ fun x => ?_⟩⟩
    · rw [w460362 E y hy w012955, ← w575353, w460362 E₀ _ w964983.P.w350410 w450000]
      exact le_antisymm ((congrArg rank ((mul_nonsing_inv_cancel_left _ _ w597002.u).symm.trans (congrArg _ w597002.b.symm))).trans_le
        ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))) ((congrArg rank ((nonsing_inv_mul_cancel_left _ _ w597002.u).symm.trans
          (congrArg _ w597002.a.symm))).trans_le ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)))
    · have a0 : ad D.L ℂ (v337716 y) *ᵥ (x - D.pm y *ᵥ x - D.v132842 y *ᵥ x) = 0 := by
        simp only [w243478, w843047, w063846.w046811, mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, v783488.w851393.w778835 (w959996 hy)]
        module
      have w570428 : s.w a ≠ 2 := by simp [h]
      have := w454046 a (x - D.pm y *ᵥ x - D.v132842 y *ᵥ x)
      rw [w512220, add_mulVec, w758509, smul_mulVec, a0, smul_zero, zero_add, w187560 a _ w570428 ((v783488.w851393.shift p1 _).trans (by
        rw [a0, mulVec_zero, zero_add])), dotProduct_sub, dotProduct_sub, w187560 a _ w570428 (w366738 (w959996 hy) x), h] at this
      rw [← dotProduct_mulVec]
      simp only [Fin.val_zero, Nat.cast_zero] at this
      linear_combination -this
  have tV : ∀ Q ∈ 𝒬, w582664 ε V (P.τ Q) = w582664 (Int.castRingHom ℂ) E₀ Q := fun Q m => by
    obtain ⟨η, e⟩ := (μ.hom y hy).1
    obtain ⟨S, s1, s2⟩ := lift hy ev e
    obtain ⟨T, t1, t2⟩ := lift hy (w445168.const hy E₀) e
    have := congrArg (MvPolynomial.map η.toRingHom) (MvPolynomial.map_injective (μ.O y).val.toRingHom Subtype.val_injective
      (a₁ := w582664 (φ.codRestrict (μ.O y) fun a => (v a).1) S (P.τ Q)) (a₂ := w582664 (Int.castRingHom _) T Q) (by
        rw [w388901, w388901, s1, t1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact t Q m))
    rwa [w388901, w388901, s2, t2, RingHom.ext_int (RingHom.comp _ (Int.castRingHom _)) (Int.castRingHom _),
      show η.toRingHom.comp _ = ε from RingHom.ext fun a => (e _).trans (v a).2] at this
  refine ⟨fun i => ⟨g * V * X, (w136914 _).2 ⟨⟨.of_mul_eq_one (E₀ * (Y * g⁻¹)) (by rw [← Matrix.mul_assoc, w417174, w679729]), fun x => v745273 hX ?_⟩,
    fun Q m => by rw [w759329, w759329, i.2 Q m, w092143, tV Q m, ← w759329, hX, w159461]⟩, w417174.symm⟩, fun ⟨k, m, e⟩ => ⟨gi, fun Q a => by
      rw [← mul_one g, ← hY, ← Matrix.mul_assoc, e, w759329, w759329, ((w136914 k).1 m).2 Q a, w092143, ← tV Q a, ← w759329, hY, w159461]⟩⟩
  have := w702372 (X *ᵥ x)
  rw [mulVec_mulVec, hX, one_mulVec] at this
  rw [Matrix.mul_assoc _ _ E₀, ← this, ← Matrix.mul_assoc, w417174, lE, Matrix.mul_assoc (ad _ _ _), w417174, mulVec_mulVec]

end w581521.w704916.P
