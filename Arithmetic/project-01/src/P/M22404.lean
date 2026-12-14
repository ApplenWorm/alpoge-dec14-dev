import P.M97399
import P.M04116
set_option autoImplicit false
noncomputable section
namespace w740347.w196953.w339835
open Filter Submodule

variable {F K L σ : Type} [Field F] [Field K] [Field L] [Fintype σ] [DecidableEq σ] {W : ValuationSubring K} {a b : K} {p : ℕ} {i : σ}
def v153280 (W : ValuationSubring K) : W →+* w452652 W := IsLocalRing.residue W
theorem w579117 (a : W) : w398963 W a = v153280 W a := dif_pos a.2
theorem w485818 (h : a ∈ W) (k : b ∈ W) : w398963 W (a * b) = w398963 W a * w398963 W b :=
  (w579117 (⟨a, h⟩ * ⟨b, k⟩)).trans ((map_mul ..).trans (congrArg₂ _ (w579117 _).symm (w579117 _).symm))
theorem w571952 (h : a ∈ W) (k : b ∈ W) : w398963 W (a + b) = w398963 W a + w398963 W b :=
  (w579117 (⟨a, h⟩ + ⟨b, k⟩)).trans ((map_add ..).trans (congrArg₂ _ (w579117 _).symm (w579117 _).symm))
theorem w606341 (h : a ∈ W) (n : ℕ) : w398963 W (a ^ n) = w398963 W a ^ n :=
  (w579117 (⟨a, h⟩ ^ n)).trans ((map_pow ..).trans (congrArg (· ^ n) (w579117 _).symm))
theorem w360410 : w398963 W 0 = 0 := (w579117 0).trans (map_zero _)
theorem w039424 (n : a ≠ 0) (h : a ∈ W) (k : a⁻¹ ∈ W) : w398963 W a ≠ 0 := left_ne_zero_of_mul_eq_one
  ((w485818 h k).symm.trans ((congrArg _ (mul_inv_cancel₀ n)).trans ((w579117 1).trans (map_one _))))
theorem w964449 {A : Matrix σ σ K} (h : ∀ i j, A i j ∈ W) : w398963 W A.det = (Matrix.of fun i j => w398963 W (A i j)).det := by
  have e : A.det = ((Matrix.of fun i j => (⟨_, h i j⟩ : W)).det : W) := (W.subtype.map_det (Matrix.of fun i j => ⟨_, h i j⟩)).symm
  rw [e, w579117, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (w579117 ⟨_, h i j⟩).symm)
theorem w443571 [CharZero K] [CharZero L] [Algebra K L] (V : ValuationSubring ℚ) (W : ValuationSubring K) (W' : ValuationSubring L) [o : w878349 V W]
    [o' : w878349 V W'] [w696705 : w878349 W W'] (c : w452652 V) : ∃ q : ℚ, (q : K) ∈ W ∧ (q : L) ∈ W' ∧ (∀ x : w452652 W', c • x = w398963 W' q * x ∧ c • x = w398963 W q • x) ∧
      ∀ u : σ → w452652 W, (w398963 W q, w398963 W q) ∈ w820043 u i := by
  obtain ⟨q, rfl⟩ : ∃ q, v153280 V q = c := IsLocalRing.residue_surjective c
  have e : o'.β (v153280 V q) = w398963 W' q.1 := w579117 q ▸ o'.w221899.2 q
  refine ⟨q, o.w221899.1.ge q.2, o'.w221899.1.ge q.2, fun x => ⟨congrArg (· * x) e, congrArg (· * x) (e.trans ?_)⟩, fun u => ?_⟩
  · rw [w696705.w221899.2, map_ratCast]
  · rw [show w398963 W q.1 = o.β (v153280 V q) from w579117 q ▸ (o.w221899.2 q).symm]
    exact w860641 (W := V.toSubring) (o.β.comp (v153280 V)) q
theorem w035321 {z : σ → L} {C C' : L →+ L} (h : w033648 p z C) (h' : w033648 p z C') (g : L) : C g = C' g := by
  obtain ⟨a, rfl⟩ := h.gen g
  simp only [map_sum, h.lin, h'.lin, h.mon, h'.mon]
theorem w435907 (w023119 : w673941) (w683317 : w492923) (w219048 : w631695) [Algebra F K] [Algebra F L] [CharP F p] [CharP K p] [PerfectField F] (hp : p.Prime)
    (β : K →+* L) {v : σ → K} {D D'} (f : w196953 (k := F) (β ∘ v) D) (f' : w196953 (k := F) v D') {z C} (c : w033648 p z C) (n : v511422 D z ≠ 0) {h x : L} {y}
    (e : (w081230 β (h ^ p * v511422 D z * x), y) ∈ w820043 v i) : ∃ y, (w081230 β (h * v511422 D z * C x), y) ∈ w820043 v i := by
  obtain ⟨C₁, c₁⟩ := w023119 p F L σ _ D hp f
  obtain ⟨C₂, c₂⟩ := w023119 p F K σ _ D' hp f'
  obtain ⟨C₃, c₃, k⟩ := w683317 p F L σ _ D hp f C₁ z c₁ n
  rw [w035321 c c₃, mul_assoc, mul_comm (v511422 D z), ← k, ← c₁.lin, (w219048 p K L σ β v C₂ C₁ hp c₂ c₁).2, mul_comm x, ← mul_assoc]
  exact w094945 hp.pos c₂.lin c₂.mon e
variable {W : w696482} (R : v035323 W) [w682062 K] [w682062 L] {v : σ → K}
include R
theorem w452317 (h : (a, b) ∈ w820043 v i) : ∀ᶠ p in w727035, a ∈ W K p ∧ b ∈ W K p ∧ (w398963 (W K p) a, w398963 (W K p) b) ∈ w820043 (w398963 (W K p) ∘ v) i := by
  obtain ⟨d, k⟩ := w018683 h
  filter_upwards [R.mem K a, R.mem K b, R.mem K d, eventually_all.2 fun j => R.mem K (v j)] with p x y z w
  refine ⟨x, y, ?_⟩
  rw [show w398963 _ a = _ from w579117 ⟨a, x⟩, show w398963 _ b = _ from w579117 ⟨b, y⟩, show w398963 (W K p) ∘ v = v153280 _ ∘ fun j => ⟨v j, w j⟩ from
    funext fun j => w579117 ⟨_, w j⟩]
  exact k _ _ (W K p).subtype _ _ _ _ ⟨d, z⟩ Subtype.val_injective rfl rfl rfl rfl
theorem w000737 [Algebra K L] {A : ValuationSubring K} (e : ∀ a ∈ A, ∃ b, (a, b) ∈ w820043 v i) {m : Set L} {x : L} (h : x ∈ span A m) :
    ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W L p)], w398963 (W L p) x ∈ span ((w820043 (w398963 (W K p) ∘ v) i).map (RingHom.fst _ _)) (w398963 (W L p) '' m) := by
  induction h using span_induction with
  | mem x h => exact .of_forall fun p _ => subset_span ⟨x, h, rfl⟩
  | zero => exact .of_forall fun p _ => w360410 (W := W L p) ▸ zero_mem _
  | add x y _ _ a b =>
    filter_upwards [a, b, R.mem L x, R.mem L y] with p a b c d _
    rw [w571952 c d]; exact add_mem a b
  | smul c x _ a =>
    obtain ⟨y, e⟩ := e c c.2
    filter_upwards [a, w452317 R e, R.mem L x] with p a b d o
    rw [show c • x = algebraMap K L c * x from Algebra.smul_def c.1 x, w485818 (W := W L p) (a := algebraMap K L c) (o.w221899.1.ge b.1) d, ← o.w221899.2]
    exact smul_mem _ (⟨_, _, b.2.2, rfl⟩ : (w820043 (w398963 (W K p) ∘ v) i).map (RingHom.fst _ _)) a
theorem w888474 (w537204 : w705646) [w682062 ℚ] {G H : Submodule ℚ L} (g : G.FG) (h : H.FG) (n : ℕ) : ∀ᶠ p in w727035, ∀ [w878349 (W ℚ p) (W L p)],
    w199037 (W ℚ p) (W L p) (G ^ n * H) = w199037 _ _ G ^ n * w199037 _ _ H := by
  induction n with
  | zero => exact .of_forall fun p _ => by simp
  | succ n ih =>
    filter_upwards [ih, ((w537204 W R ℚ L).2.2.2 _ _ g ((g.pow n).mul h)).1] with p a b _
    rw [pow_succ', mul_assoc, b.1, a, pow_succ', mul_assoc]
omit R [w682062 K] in
theorem v121055 {u : σ → L} {D} (f : w196953 (k := ℚ) u D) : ∃ (K : Type) (_ : Field K) (_ : w682062 K) (_ : Algebra K L) (v : σ → K) (D' : _),
    FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ ∧ w196953 (k := ℚ) v D' := by
  obtain ⟨K, _, _, _, v, fin, rfl, top⟩ := v929462 u f.fin
  choose D' h using fun a => w107538 top (D a) (f.dual a)
  refine ⟨K, _, ⟨(w002497 top).1, fun a h => ?_⟩, _, v, D', fin, rfl, top, h, .of_comp (algebraMap K L).toRatAlgHom f.ind, (w002497 top).2.1,
    (w002497 top).2.2⟩
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (w682062.reg _ (h.algHom (algebraMap K L).toRatAlgHom))
  exact IntermediateField.mem_bot.2 ⟨q, (algebraMap K L).injective ((map_ratCast _ q).trans e)⟩

omit R in
theorem val (w537204 : w705646) (w595857 : w972588) (w023119 : w673941) (w683317 : w492923) (w219048 : w631695) : w026662 := by
  intro W R L σ _ _ _ _ z _ s G I H _ s0 fg w941228 M O u i D w w357546 w113447 f w269440 w579066 hy g w656176
  refine or_iff_not_imp_left.2 fun w757149 => ?_
  have : w682062 ℚ := ⟨⟨∅, eq_top_iff.2 fun x _ => IntermediateField.algebraMap_mem _ x⟩, fun a _ => IntermediateField.algebraMap_mem _ a⟩
  obtain ⟨K, _, _, _, v, D', fin, rfl, top, f'⟩ := v121055 f
  obtain ⟨A, h, n, m, κ, T, w521630, w847787, w977435, hT, lt, n1, w570428⟩ := pre f'.ind top O w269440.1 w269440.2.1 w269440.2.2 I fg w941228 w357546 s0 w579066 hy w656176 (not_lt.1 w757149)
  refine ⟨_, lt, ?_⟩
  obtain ⟨w412504, rfl⟩ := id w357546
  obtain ⟨w055576, rfl⟩ := id fg
  choose t ht using fun r => (fg.pow n).mul (w941228 r)
  choose y hy using fun x : m => w521630 _ (n1 x x.2).1
  have k := w537204 W R ℚ L
  filter_upwards [w113447, (w537204 W R K L).1, (w537204 W R ℚ K).1, k.2.2.1 _ w412504.finite_toSet, k.2.2.1 _ w055576.finite_toSet,
    (eventually_all_finset I).2 fun r u => (k.2.2.1 _ (t r).finite_toSet).and ((w888474 R w537204 fg (w941228 r) n).and ((eventually_all_finset (t r)).2
      fun x a => (R.mem L x).and (w000737 R w521630 (w570428 r u x (ht r ▸ subset_span a))))),
    (k.2.2.2 _ _ w357546 w357546).2 ((algebraMap K L).toRatAlgHom.toLinearMap ∘ₗ T), (w595857 W R K L).1 fin, (w595857 W R L L).2 σ _ D f,
    (w595857 W R K K).2 σ v D' f', R.mem L h, R.mem L (v511422 D z), R.mem L (v511422 D z)⁻¹, eventually_all.2 fun j => R.mem L (z j), w452317 R w977435,
    (eventually_all_finset w412504).2 fun x a => (R.mem L x).and (w452317 R (hT x (subset_span a))),
    eventually_all.2 fun x : m => (R.mem L x).and ((w452317 R (hy x)).and ((eventually_all_finset w055576).2 fun γ a => (R.mem L γ).and
      (w000737 R w521630 ((n1 x x.2).2 γ (subset_span a))))), mem_inf_of_left (eventually_ge_atTop (s * n + I.sup id)),
    mem_inf_of_right (mem_principal_self _)] with p w113447 ⟨⟨o⟩, _, _⟩ ⟨⟨_⟩, _, _⟩ bM bG w452174 w384715 tr fL w413455 w005041 w359042 w759308 w646542 w977435 w717726 em lp hp
  intro _ C c j r w111573 w855738 γ hγ
  obtain ⟨D₁, f₁, d₁⟩ := fL
  obtain ⟨D₂, f₂, -⟩ := w413455
  have w683407 : v511422 D₁ (w398963 (W L p) ∘ z) = w398963 _ (v511422 D z) := by
    refine .trans ?_ (w964449 fun a b => (d₁ a _ (w646542 b)).1).symm
    exact congrArg Matrix.det (Matrix.ext fun a b => (d₁ a _ (w646542 b)).2)
  rw [show w398963 (W L p) ∘ algebraMap K L ∘ v = o.β ∘ w398963 (W K p) ∘ v from funext fun j => (o.w221899.2 _).symm] at f₁
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + n := by
    refine Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_left ?_ s0)
    have : r ≤ I.sup id := Finset.le_sup (f := id) w111573
    have : s * n + I.sup id ≤ p := lp
    omega
  have sc := w443571 (i := i) (W ℚ p) (W K p) (W L p)
  obtain ⟨y₁, b⟩ : ∃ y, (w081230 o.β (w398963 _ h ^ p * v511422 D₁ (w398963 (W L p) ∘ z) * γ), y) ∈ w820043 (w398963 (W K p) ∘ v) i := by
    rw [w683407, show w398963 (W L p) h ^ p = (w398963 _ h ^ s) ^ j * w398963 _ h ^ (s * n + r) by
      rw [← pow_mul, ← pow_add, ← add_assoc, ← mul_add, ← w855738], mul_assoc (_ ^ j)]
    refine w006465 (k := w452652 (W ℚ p)) _ (fun c => (sc c).elim fun q e => ⟨_, e.2.2.2 _, fun x => (e.2.2.1 x).2⟩) (t := w398963 _ '' w055576)
      (t' := w398963 _ '' t r) (m := w398963 _ '' m) ?_ ?_ j ?_
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, w694113, e2⟩ := em ⟨x, a⟩
      refine ⟨⟨_, (tr.2 x e1).2.symm ▸ w694113.2.2⟩, ?_⟩
      rintro _ ⟨γ, b, rfl⟩
      rw [← w606341 w005041, ← w485818 (pow_mem w005041 s) (e2 γ b).1, ← w485818 (mul_mem (pow_mem w005041 s) (e2 γ b).1) e1]
      exact (e2 γ b).2
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, e2⟩ := (w452174 r w111573).2.2 x a
      rw [mul_right_comm, ← w606341 w005041, ← w485818 (pow_mem w005041 _) e1, ← w485818 (mul_mem (pow_mem w005041 _) e1) w359042]
      exact e2
    · obtain ⟨w747348, w583709, -⟩ := w452174 r w111573
      rwa [← bG.1, ← w747348.1, ht, w583709, ← mul_assoc, ← pow_add]
  obtain ⟨y₂, b⟩ := w435907 w023119 w683317 w219048 hp o.β f₁ f₂ c (w683407 ▸ w039424 w847787 w359042 w759308) b
  obtain ⟨x, w790841, w653220, -, e, d⟩ : ∃ x ∈ span ℚ (w412504 : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ w398963 _ x = C γ ∧
      (w398963 _ κ * Algebra.trace _ _ (w398963 _ h * w398963 _ (v511422 D z) * C γ), w398963 _ (T x)) ∈ w820043 (w398963 (W K p) ∘ v) i := by
    refine span_induction (p := fun y _ => ∃ x ∈ span ℚ (w412504 : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ w398963 _ x = y ∧
      (w398963 _ κ * Algebra.trace _ _ (w398963 _ h * w398963 _ (v511422 D z) * y), w398963 _ (T x)) ∈ w820043 (w398963 (W K p) ∘ v) i) ?_
      ⟨0, zero_mem _, zero_mem _, by simp, w360410, by
        rw [mul_zero, map_zero, mul_zero, map_zero, w360410]; exact zero_mem _⟩ ?_ ?_ (bM.1.le (subset_span (w113447 C c _ r w111573 w855738 γ hγ)))
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, -, e2, w694113⟩ := w717726 x a
      have := tr.2 _ (mul_mem (mul_mem w005041 w359042) e1)
      refine ⟨x, subset_span a, e1, e2, rfl, ?_⟩
      rwa [← w485818 w005041 w359042, ← w485818 (mul_mem w005041 w359042) e1, this.2, ← w485818 w977435.1 this.1]
    · rintro _ _ - - ⟨x, a1, a2, a3, rfl, w560602⟩ ⟨x', w747348, w583709, w462446, rfl, w810668⟩
      refine ⟨x + x', add_mem a1 w747348, add_mem a2 w583709, map_add T x x' ▸ add_mem a3 w462446, w571952 a2 w583709, ?_⟩
      rw [map_add, w571952 a3 w462446, mul_add, map_add, mul_add]
      exact add_mem w560602 w810668
    · rintro c _ - ⟨x, a1, a2, a3, rfl, w560602⟩
      obtain ⟨q, w087246, w105579, e, b⟩ := sc c
      refine ⟨q • x, smul_mem _ q a1, ?_⟩
      rw [map_smul, Rat.smul_def, Rat.smul_def, w485818 w105579 a2, w485818 w087246 a3, mul_smul_comm, (e (_ * _)).2, map_smul, smul_eq_mul, mul_left_comm]
      exact ⟨mul_mem w105579 a2, mul_mem w087246 a3, (e _).1.symm, mul_mem (b _) w560602⟩
  rw [w683407] at b
  obtain ⟨x', a1, a2, a3⟩ := (w384715 x w790841 w653220).2 ((o.w221899.2 _).symm.trans (by
    rw [v584265 f₂.ind d (mul_mem w977435.2.2 b), w360410, zero_mul, map_zero]))
  exact ⟨x', ⟨a1, (map_eq_zero (algebraMap K L)).1 a2⟩, a3.trans e⟩

end w740347.w196953.w339835
theorem w740347.w196953.val (w537204 : w705646) (w595857 : w972588) (w023119 : w673941) (w683317 : w492923) (w219048 : w631695) : w026662 := w339835.val w537204 w595857 w023119 w683317 w219048
