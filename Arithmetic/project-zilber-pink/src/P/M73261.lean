import P.M00708

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w466249
open w581521 Matrix Complex w581521.L w581521.w926680.A w581521.w569026.w544176 Function w105255
open W (v699051)
open w926680 (w277309 w380327 w816164 w738794 w917840)
open w964983 (v930430 w731612 w379299)
open w964983.P (w350410 w893910 w744003)
open N (v298013 w165337)
open Z.w384949 (w731153 w104969 w568519 w818455 w310978)
section
variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : w295602 D.n ℝ} {x y : w295602 H.n ℝ}
structure w310518 (H D : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : w295602 D.n ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  w684624 : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
namespace w310518
variable (h : w310518 H D φ z)
include h
theorem pm (y : w295602 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  have a : D.w046811 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.w046811 y := by
    rw [w063846.w046811, w063846.w046811, w108612, w108612, ← w709852, ← w709852, w512220, Matrix.add_mul, h.hom, h.w684624, add_zero]
  w102928 _ (w665977 (w102928 I a) (w393643 a))
theorem w824817 (y : w295602 H.n ℝ) : D.w046811 (φ *ᵥ y + z) *ᵥ v337716 z = (0 : ℂ) • v337716 z := by
  rw [w427907, w512220, add_mulVec, w605519 (φ *ᵥ y), mulVec_mulVec, h.w684624, zero_mulVec, neg_zero, w567354, add_zero, w836294, map_zero, zero_smul]
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := w842948 (w190283 (w206999 (h.pm x) (h.pm y)) (w206999 (w665977 w883966 (h.pm x)) (w665977 w883966 (h.pm y))))
    (((w172982 D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((w172982 H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [w063846.co, w063846.co, w842049.w545826, mulVec_add, (w766560 (h.w824817 x)).1, w555077 (h.pm x), mulVec_smul, ← w555077 k]
  simp
theorem w414667 (k : w738794) {f : w295602 D.n ℝ → ℂ} (a : f ∈ D.w414667) : (fun y => f (φ *ᵥ y + z)) ∈ H.w414667 := by
  obtain ⟨a, C, c, b⟩ := a
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ w350410)).1 f).1 a
  refine ⟨⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co w350410 hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co w350410 hx))⟩,
    |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem w423326 : w310518 H (w744003 (h.mem _ w350410)) φ z := ⟨h.hom, h.w684624, fun y hy => (w964983.P.w088943 _).ge (h.mem y hy)⟩
end w310518

theorem w754449 (cn : w731612) (hz : z ∈ D.X) : ∃ u ∈ D.w414667, ∀ y ∈ D.X, u y ≠ 0 ∧ ∀ g, w379299 D g →
    u (g *ᵥ y) * w917840 D g y = w917840 (w744003 hz) g y * u y := by
  obtain ⟨G, G', r, r', e, f⟩ := w568519 hz
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ z := by rw [← f, i.symm.v153197]
  have j : ∀ M y, (w744003 hz).w825404 M y = D.w825404 (i.w391106 M) (G' *ᵥ y) := fun M y => (i.w825404 (m := w964983.P.v749107 hz) (m' := D.mem) f' M y).symm
  have o : ∀ y ∈ D.X, ∀ M, (w744003 hz).w825404 M y * w917840 D G' y = D.w825404 (G'.map ofReal * M) y := fun y m M => by
    rw [j, ← w129199 r' m, i.w343873, mul_assoc, w310978 e, mul_one]
  exact ⟨w917840 D G', w964983.P.w006277 cn (G'.map ofReal), fun y m => ⟨((cn D).1 _ (w731153 r'.1) _ m _ (w104969 r' m)).1, fun g p =>
    (w129199 p m _).symm.trans (o y m _).symm⟩⟩

theorem w110257 (cn : w731612) (hz : z ∈ D.X) : w917840 D 1 z = 1 := by
  rw [w917840, Matrix.map_one _ ofReal_zero ofReal_one, w964983.P.w827375 cn hz]
theorem w795199 : D.co z z = 0 := by
  rw [w063846.co, (w766560 (s := 0) (by rw [w427907, w567354, w836294, map_zero, zero_smul])).1]; simp

theorem v456095 (cn : w731612) {t₀ t u v : w295602 D.n ℝ} {g : w427199 D.n ℝ} (c₀ : ad D.L ℝ t₀ * φ = 0) (c : ad D.L ℝ t * φ = 0)
    (b : D.y₀ = φ *ᵥ y + t₀) (m : φ *ᵥ y + t ∈ D.X) (m₀ : φ *ᵥ x + t₀ ∈ D.X) (m₁ : φ *ᵥ x + t ∈ D.X)
    (w : D.co D.y₀ (φ *ᵥ y + t) = v337716 u + I • v337716 v) (w144888 : ad D.L ℝ u * φ = 0) (w321856 : ad D.L ℝ v * φ = 0) (a : v298013 D g)
    (f : ∀ s, ad D.L ℝ s * φ = 0 → g *ᵥ s = s) : w917840 D g (φ *ᵥ x + t) = w917840 D g (φ *ᵥ x + t₀) := by
  obtain ⟨n1, w570428, w074350⟩ := w964983.P.w667821 w172982 w337615 m
  have w247127 : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * φ.map ofReal = 0 := by
    rw [w, w512220, w758509, Matrix.add_mul, Matrix.smul_mul, w108612, w108612, ← w709852, ← w709852, w144888, w321856, Matrix.map_zero _ ofReal_zero,
      smul_zero, add_zero]
  have w187560 : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * g.map ofReal = g.map ofReal * ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) := by
    rw [(w731153 a).2, w, mulVec_add, mulVec_smul, ← w801708, ← w801708, f u w144888, f v w321856]
  have e1 : w964983.P.E D (φ *ᵥ y + t) * φ.map ofReal = φ.map ofReal := by
    rw [w964983.P.E, w063846.e2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, pow_two, Matrix.mul_assoc, w247127]; simp
  have e2 : w964983.P.E D (φ *ᵥ y + t) * g.map ofReal = g.map ofReal * w964983.P.E D (φ *ᵥ y + t) :=
    w190283 (w190283 w883966 w187560) (w102928 _ (w393643 w187560))
  generalize w964983.P.E D (φ *ᵥ y + t) = N at n1 w570428 w074350 e1 e2
  have k : ∀ M y, D.w825404 (N * M) y = D.w825404 M y := fun M y => by rw [w063846.w825404, w063846.w825404, ← mul_assoc _ N, w074350]
  have d : ∀ y, v337716 (φ *ᵥ y + t) - N *ᵥ v337716 (φ *ᵥ y + t₀) = v337716 t - N *ᵥ v337716 t₀ := fun y => by
    rw [w842049.w545826, w842049.w545826, mulVec_add, mulVec_mulVec, e1, add_sub_add_left_eq_sub]
  have o : ∀ {s}, ad D.L ℝ s * φ = 0 → ∀ y, ad D.L ℂ (v337716 (φ *ᵥ y)) *ᵥ v337716 s = 0 := fun e y => by
    rw [w108612, ← w801708, w605519, mulVec_mulVec, e, zero_mulVec, neg_zero, w836294, map_zero]
  have r : ∀ y, D.w046811 (φ *ᵥ y + t) *ᵥ (v337716 t - N *ᵥ v337716 t₀) = D.w046811 t *ᵥ (v337716 t - N *ᵥ v337716 t₀) := fun y => by
    have := n1.2 (v337716 (φ *ᵥ y))
    rw [show N *ᵥ v337716 (φ *ᵥ y) = v337716 (φ *ᵥ y) by rw [w801708, mulVec_mulVec, e1]] at this
    rw [w063846.w046811, w842049.w545826, ← w801708, w512220, add_mulVec, mulVec_sub, o c, w555077 this.symm, o c₀, mulVec_zero, sub_zero, zero_add, w063846.w046811]
  have p := w570428.2
  rw [b, d] at p
  have q : D.w046811 (φ *ᵥ y + t) *ᵥ (v337716 t - N *ᵥ v337716 t₀) = I • (v337716 t - N *ᵥ v337716 t₀) := by
    rw [← p, mulVec_mulVec, w964983.P.w400558 m, smul_mulVec]
  have := w964983.P.w984706 w172982 w337615 m₀ n1 (y' := φ *ᵥ x + t) ⟨m₁, by
    rw [d, (w766560 ((r x).trans ((r y).symm.trans q))).2, ← (w766560 q).2, p]⟩ (g.map ofReal)
  rw [← e2, k, ← mul_one N, k, w964983.P.w827375 cn m₀, mul_one] at this
  exact this.symm

theorem w702100 (hz : z ∈ D.X) {v : w295602 D.n ℝ} (e : ad D.L ℝ z *ᵥ v = 0) (n : v ≠ 0) : v ⬝ᵥ w825663 D.L ℝ *ᵥ v < 0 := by
  have := (w964983.P.v749107 hz).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_zero,
    smul_zero, add_zero, dotProduct_neg, neg_pos] at this
theorem w243948 {q : ℝ} (h : w842049 H D φ z q) (n : H.y₀ ≠ 0) : 0 < q := by
  have a := w702100 (h.mem _ w350410) (v := φ *ᵥ H.y₀) (by rw [w555077 (h.w215231 _), w567354, mulVec_zero])
    fun e => n (h.inj (e.trans (mulVec_zero φ).symm))
  rw [← vecMul_transpose φ, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, h.w825663, smul_mulVec, dotProduct_smul] at a
  exact pos_of_mul_neg_left a (w702100 w350410 (w567354 _) n).le
end

section
variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : w473129 D.n}
theorem w073904 (f : ∀ t, ad D.L ℚ t * φ = 0 → w430843 γ *ᵥ t = t) (t : w295602 D.n ℝ) (c : ad D.L ℝ t * w343542 φ = 0) : w656176 ℝ γ *ᵥ t = t :=
  (w934931 (U := LinearMap.eqLocus (w277309 γ).mulVecLin LinearMap.id) (W := LinearMap.eqLocus (w656176 ℝ γ).mulVecLin LinearMap.id)).2
    (fun x (e : w277309 γ *ᵥ x = x) => show w656176 ℝ γ *ᵥ w729349 x = w729349 x by rw [← w555943, w506176, e]) (w990276.2 fun l => f _ (Matrix.ext fun i j => by
      have := congrFun (w194913 (L := D.L) l t (φ *ᵥ Pi.single j 1)) i
      rw [← w506176, mulVec_mulVec, c, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero l)))
theorem v241270 (s : v699051 H) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (n : φ ≠ 0) : φ.rank = H.n := by
  have k : LinearMap.ker φ.mulVecLin = ⊥ := (s.2 _ fun x y (e : φ *ᵥ y = 0) => show φ *ᵥ _ = 0 by
    rw [← w555077 (a x).symm, e, mulVec_zero]).resolve_right fun t => n (mulVec_injective (funext fun v =>
      (show φ *ᵥ v = 0 from t.ge Submodule.mem_top).trans (zero_mulVec v).symm))
  have := φ.mulVecLin.finrank_range_add_finrank_ker
  rwa [k, finrank_bot, add_zero, Module.finrank_fin_fun] at this
theorem w562895 (s : v699051 H) {q : ℚ} (n : φ = 0) (k : φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ) : q = 0 := by
  have : NeZero H.n := ⟨(w569026.w708367.w951349 s).ne'⟩
  rw [n, Matrix.mul_zero] at k
  exact (smul_eq_zero.1 k.symm).resolve_right fun e => w084195 (R := ℚ) H.mem (by rw [e, det_zero])
end

variable {D D' : w063846} {m : ℕ} {E : Fin m → w063846} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : w295602 D'.n ℝ} {y : w295602 D.n ℝ} {j : Fin m} {q : ℚ}
variable (π ι α z j) in
def w514042 (y : w295602 D.n ℝ) : w295602 D'.n ℝ := w343542 α *ᵥ (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y) + z
theorem v873229 (y x) : w343542 α *ᵥ (w343542 (ι j) *ᵥ x + (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y)) + z = w343542 (α * ι j) *ᵥ x + w514042 π ι α z j y := by
  rw [mulVec_add, mulVec_mulVec x, w932100, add_assoc, w514042]
variable (π ι j) in
theorem v310244 (y) : w343542 α *ᵥ y + z = w343542 (α * ι j) *ᵥ w343542 (π j) *ᵥ y + w514042 π ι α z j y := by rw [← v873229, add_sub_cancel]
variable (c : v821721 D E π ι)
include c
theorem w578995 (x y) : w343542 (π j) *ᵥ (w343542 (ι j) *ᵥ x + (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y)) = x := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (w343542 (π j)), c.o', one_mulVec, one_mulVec, sub_self, add_zero]
theorem w349374 {i} (n : i ≠ j) (x y) : w343542 (π i) *ᵥ (w343542 (ι j) *ᵥ x + (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y)) = w343542 (π i) *ᵥ y := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (w343542 (π i)), c.z' i j n, zero_mulVec, zero_mulVec, sub_zero, zero_add]
theorem v056009 (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (j x) :
    α * ι j * ad (E j).L ℚ x = ad D'.L ℚ ((α * ι j) *ᵥ x) * (α * ι j) := by
  rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← l, Matrix.mul_assoc, Matrix.mul_assoc, c.w475049, mulVec_mulVec, c.o, one_mulVec]
variable (h : w310518 D D' (w343542 α) z)
include h
theorem v452230 {u} (e : w343542 (π j) *ᵥ u = 0) : ad D'.L ℝ (w343542 α *ᵥ u) * w343542 (α * ι j) = 0 := by
  rw [w932100, ← Matrix.mul_assoc, h.hom, Matrix.mul_assoc, c.w119288, e, w611040, Matrix.mul_zero, Matrix.mul_zero]
theorem w908345 (j y) : ad D'.L ℝ (w514042 π ι α z j y) * w343542 (α * ι j) = 0 := by
  rw [w514042, w512220, Matrix.add_mul, v452230 c h (by simpa using w578995 c (j := j) 0 y), w932100, ← Matrix.mul_assoc, h.w684624, Matrix.zero_mul, add_zero]
theorem w377402 (hy : y ∈ D.X) (x) (hx : x ∈ (E j).X) : w343542 (α * ι j) *ᵥ x + w514042 π ι α z j y ∈ D'.X := by
  rw [← v873229]; exact h.mem _ ((c.e721402 hy j).mem x hx)
variable (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : (α * ι j)ᵀ * w825663 D'.L ℚ * (α * ι j) = q • w825663 (E j).L ℚ)
include l k
theorem w804005 (n : α * ι j ≠ 0) : w842049 (E j) D' (w343542 (α * ι j)) (w514042 π ι α z j D.y₀) q :=
  w477189 (v241270 (c.s j) (v056009 c l j) n) (v056009 c l j) (fun x => by rw [← w506176, mulVec_mulVec, w908345 c h, zero_mulVec]) (w377402 c h w350410) k
theorem w374192 : 0 ≤ q := by
  by_cases n : α * ι j = 0
  · exact (w562895 (c.s j) n k).ge
  · exact_mod_cast (w243948 (w804005 c h l k n) (c.s j).1).le
theorem v122109 (cn : w731612) (w857745 : w569026.w260610) (bs : D'.y₀ = w343542 α *ᵥ D.y₀ + z) {γ : w473129 D'.n} {δ : w473129 (E j).n} {a b n : ℕ} (w085426 : (b : ℝ) * q = a)
    (w807418 : D'.n ≤ n) (g : γ ∈ D'.w499190 3) (d : δ ∈ (E j).w499190 3) (e : w430843 γ * (α * ι j) = α * ι j * w430843 δ)
    (f : ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → w430843 γ *ᵥ t = t) (hy : y ∈ D.X) :
    w656176 ℝ γ *ᵥ (w343542 α *ᵥ y + z) = w343542 α *ᵥ (w343542 (ι j) *ᵥ v089970 δ (w343542 (π j) *ᵥ y) + (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y)) + z ∧
      w917840 D' (w656176 ℝ γ) (w343542 α *ᵥ y + z) ^ (b * n.factorial) = w917840 (E j) (w656176 ℝ δ) (w343542 (π j) *ᵥ y) ^ (a * n.factorial) := by
  have e' := w886577 (D := E j) (D' := D') e
  refine ⟨by rw [v873229, v310244 π ι j]; exact w678249 ⟨e', w073904 f _ (w908345 c h j y)⟩ _, ?_⟩
  by_cases n0 : α * ι j = 0
  · rw [n0] at f
    rw [w562895 (c.s j) n0 k, Rat.cast_zero, mul_zero] at w085426
    rw [show w656176 ℝ γ = 1 from w382937 fun v => (w073904 f v (by
      rw [show w343542 (0 : Matrix (Fin D'.n) (Fin (E j).n) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, Matrix.mul_zero])).trans
        (one_mulVec v).symm, w110257 cn (h.mem y hy), Nat.cast_eq_zero.1 w085426.symm, one_pow, zero_mul, pow_zero]
  have b' : D'.y₀ = w343542 (α * ι j) *ᵥ (E j).y₀ + w514042 π ι α z j D.y₀ := by rw [bs, v310244 π ι j, c.b j]
  have hx := v080706 (c.h j) hy
  have w223984 := (c.e721402 hy j).mem _ w350410
  obtain ⟨u, v, w⟩ := w883369 (D.co D.y₀ (w343542 (ι j) *ᵥ (E j).y₀ + (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y)))
  have o := w734129 (c.h j) w350410 w223984
  rw [w578995 c, ← c.b j, w795199, w, mulVec_add, mulVec_smul, ← w801708, ← w801708] at o
  rw [v310244 π ι j, v456095 cn (w908345 c h j _) (w908345 c h j y) b' (w377402 c h hy _ w350410) (w377402 c h w350410 _ hx) (w377402 c h hy _ hx)
    (u := w343542 α *ᵥ u) (v := w343542 α *ᵥ v) (by rw [bs, ← v873229, h.co w350410 w223984, w, mulVec_add, mulVec_smul, w801708, w801708])
    (v452230 c h (funext fun i => by simpa [v337716] using congrArg re (congrFun o.symm i)))
    (v452230 c h (funext fun i => by simpa [v337716] using congrArg im (congrFun o.symm i))) (w818455 (la g)).1 (w073904 f)]
  exact w532367 (w804005 c h l k n0) cn b' w085426 g (v105279 w857745 (c.s j) (v241270 (c.s j) (v056009 c l j) n0) (v056009 c l j) g e fun y t => w893910 (la d) t)
    ⟨e', w073904 f _ (w908345 c h j _)⟩ w807418 hx
omit l k in
theorem all (cn : w731612) {K : Subgroup (w473129 D'.n)} (w425014 : ∀ β ∈ K, w379299 D' (w656176 ℝ β)) {b : ℕ} {a : Fin m → ℕ} {γ : Fin m → w473129 D'.n}
    {δ : ∀ j, w473129 (E j).n} (g : ∀ j, γ j ∈ K) (d : ∀ j, δ j ∈ (E j).w499190 3) (o : ∀ j, ∀ y ∈ D.X, w656176 ℝ (γ j) *ᵥ (w343542 α *ᵥ y + z) =
      w343542 α *ᵥ (w343542 (ι j) *ᵥ v089970 (δ j) (w343542 (π j) *ᵥ y) + (y - w343542 (ι j) *ᵥ w343542 (π j) *ᵥ y)) + z ∧
      w917840 D' (w656176 ℝ (γ j)) (w343542 α *ᵥ y + z) ^ b = w917840 (E j) (w656176 ℝ (δ j)) (w343542 (π j) *ᵥ y) ^ a j) (hy : y ∈ D.X) (s : Finset (Fin m)) :
    ∃ β ∈ K, ∃ x ∈ D.X, (∀ j, w343542 (π j) *ᵥ x = if j ∈ s then v089970 (δ j) (w343542 (π j) *ᵥ y) else w343542 (π j) *ᵥ y) ∧
      w656176 ℝ β *ᵥ (w343542 α *ᵥ y + z) = w343542 α *ᵥ x + z ∧
      w917840 D' (w656176 ℝ β) (w343542 α *ᵥ y + z) ^ b = ∏ j ∈ s, w917840 (E j) (w656176 ℝ (δ j)) (w343542 (π j) *ᵥ y) ^ a j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, y, hy, by simp, by rw [w533388, one_mulVec], by rw [w533388, w110257 cn (h.mem y hy), one_pow]; rfl⟩
  | insert j s n ih =>
    obtain ⟨β, w747348, x, hx, p, r, t⟩ := ih
    have pj := (p j).trans (if_neg n)
    refine ⟨γ j * β, mul_mem (g j) w747348, _, (c.e721402 hx j).mem _ (w893910 (la (d j)) (v080706 (c.h j) hx)), fun i => ?_,
      by rw [w283727, ← mulVec_mulVec, r, (o j x hx).1], ?_⟩
    · by_cases e : i = j
      · subst e; rw [w578995 c, pj, if_pos (Finset.mem_insert_self _ _)]
      · rw [w349374 c e, p i]; simp [e]
    · rw [Finset.prod_insert n, ← t, ← pj, ← (o j x hx).2, ← r, ← mul_pow, w917840, w283727, w709852, w129199 (w425014 β w747348) (h.mem y hy)]
      rfl
omit k in
theorem v537254 (cn : w731612) (w595371 : w738794) (w857745 : w569026.w260610) {M b n T W : ℕ} (w654583 : 3 ∣ M) {q : Fin m → ℚ} {a : Fin m → ℕ}
    (w433707 : ∀ j, (α * ι j)ᵀ * w825663 D'.L ℚ * (α * ι j) = q j • w825663 (E j).L ℚ) (w085426 : ∀ j, (b : ℝ) * q j = a j) (w807418 : D'.n ≤ n)
    (w592850 : ∀ j, a j * n.factorial ≤ T) {Γ : Subgroup (w473129 D.n)} (t : ∀ β ∈ Γ, w323984 D.L D.y₀ β ∧ ∀ j, ∃ δ ∈ (E j).w499190 3,
      w277309 δ * π j = π j * w277309 β ∧ ∃ γ ∈ D'.w499190 M, w430843 γ * (α * ι j) = α * ι j * w430843 δ ∧ ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → w430843 γ *ᵥ t = t)
    {Ξ : Set (w295602 D.n ℝ)} (s : Ξ ⊆ D.X) (w357546 : ∀ j, ∃ g ∈ w164613 (E j) ((E j).w499190 3) W, ∀ y ∈ Ξ, g (w343542 (π j) *ᵥ y) ≠ 0) :
    ∃ G, D.w750543 G ∧ (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.w387038 M (b * n.factorial * W * w) f →
      w380327 D Γ 1 (T * W * w) fun y => G y ^ w * f (w343542 α *ᵥ y + z) := by
  choose g g1 g2 using w357546
  obtain ⟨u, u1, w780697⟩ := w754449 cn (h.mem _ w350410)
  have G : ((fun y => u (w343542 α *ᵥ y + z)) ^ (b * n.factorial * W) * ∏ j, (fun y => g j (w343542 (π j) *ᵥ y)) ^ (T - a j * n.factorial)) ∈
      w964983.P.w902096 D := mul_mem (pow_mem (h.w414667 w595371 u1) _) (prod_mem fun j _ => pow_mem (w467579 (c.h j) (c.b j) (g1 j).1) _)
  refine ⟨_, G.1, fun y m => ?_, fun w f p => w169351.2 ⟨mul_mem (s := w964983.P.w902096 D) (pow_mem G w) (h.w414667 w595371 p.1), fun β i y hy => ?_⟩⟩
  · simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    exact mul_ne_zero (pow_ne_zero _ (w780697 _ (h.mem y (s m))).1) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (g2 j y m))
  choose δ d r γ w674330 w399631 w514551 using (t β i).2
  obtain ⟨β', w747348, x, hx, e1, e2, w694113⟩ := all c h.w423326 cn (K := D'.w499190 M) (fun β i => w818455 (la (w264008 _ i))) w674330 d (fun j y hy =>
    v122109 c h.w423326 l (w433707 j) cn w857745 rfl (w085426 j) w807418 (w264008 _ (w912113 w654583 (w674330 j))) (d j) (w399631 j) (w514551 j) hy) hy Finset.univ
  simp only [Finset.mem_univ, if_true] at e1
  obtain rfl : x = v089970 β y := (c.p x hx).symm.trans ((Finset.sum_congr rfl fun j _ => by rw [e1 j]).trans (c.w353548 (t β i).1 r hy).symm)
  replace e2 : w656176 ℝ β' *ᵥ (w343542 α *ᵥ y + z) = w343542 α *ᵥ v089970 β y + z := e2
  have f1 : f (w656176 ℝ β' *ᵥ (w343542 α *ᵥ y + z)) = D'.w825404 (v930430 D' β') _ ^ _ * _ := p.2 β' w747348 _ (h.mem y hy)
  have f2 := congrArg (· ^ (b * n.factorial)) ((w780697 _ (h.mem y hy)).2 _ (w818455 (la w747348)))
  simp only [mul_pow] at f2
  replace f2 := f2.trans (congrArg (· * _) w694113)
  have w207706 := fun j => (g1 j).2 _ (d j) _ (v080706 (c.h j) hy)
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, e1, w207706, c.w793954 r hy, ← e2, f1]
  simp only [w636683, w917840] at f2 ⊢
  generalize D'.w825404 _ (w343542 α *ᵥ y + z) = J at f2 ⊢
  have w816711 : ∀ v : Fin m → ℂ, (∏ j, v j ^ (a j * n.factorial)) ^ W * ∏ j, (v j ^ W) ^ (T - a j * n.factorial) = (∏ j, v j) ^ (T * W) :=
    fun v => by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [pow_right_comm, ← pow_add, Nat.add_sub_cancel' (w592850 j), ← pow_mul, mul_comm]
  rw [pow_mul J _ w, pow_mul _ (T * W) w, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← w816711]
  simp only [mul_pow _ (g _ _), Finset.prod_mul_distrib]
  rw [mul_right_comm (u _ ^ _), pow_mul (u _) _ W, pow_mul J _ W, ← mul_pow, f2]
  congr 2
  ring
end w399838.w561525.w466249
