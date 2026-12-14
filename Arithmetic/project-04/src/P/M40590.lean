import P.M01580
import P.M65432
import P.M07877

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (v954643 K N)}
open E291425 (w687479)

def v747052 (f : v838904 K N e) : Set (v954643 K N) := {x | x ≠ 0 ∧ ∃ (m n : ℕ) (c : K), m < n ∧ f.v089970^[n] x = c • f.v089970^[m] x}
section
variable {f : v838904 K N e}
theorem w370264 (n : ℕ) : ∀ x ∈ v747052 f, (f.v480059 n).v089970 x ∈ v747052 f := fun x ⟨a, i, j, c, b, d⟩ =>
  ⟨v838904.w928304 _ a, i, j, c ^ e ^ n, b, by
    rw [v838904.w030919, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j, add_comm i,
      Function.iterate_add_apply, Function.iterate_add_apply, d, ← v838904.w030919, v838904.w744018, v838904.w030919]⟩
theorem w776200 (n : ℕ) : (f.v480059 n).v006515 (v747052 f) (v747052 f) := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact w370264 n x a⟩
theorem w177424 : f.v006515 (v747052 f) (v747052 f) := fun x a => by simpa [v838904.w030919] using w776200 1 x a
theorem w676732 {c : K} (h : c ≠ 0) : ∀ x ∈ v747052 f, c • x ∈ v747052 f := fun x ⟨a, i, j, t, b, d⟩ =>
  ⟨smul_ne_zero h a, i, j, c ^ e ^ j * t / c ^ e ^ i, b, by
    simp only [← v838904.w030919] at d ⊢
    rw [v838904.w744018, v838904.w744018, d, smul_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h)]⟩
theorem w047900 (u : GL (Fin (N + 1)) K) : v747052 (f.conj u u) = (u.1 *ᵥ ·) '' v747052 f := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.w791188 u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  simp only [v747052, Set.mem_setOf_eq, ← s, ← mulVec_smul, i.eq_iff, i.ne_iff' (mulVec_zero _)]
theorem w932892.v957874 {p : v954643 K N → Prop} (h : w932892 k X p) (u : GL (Fin (N + 1)) K) :
    w932892 k ((u.1 *ᵥ ·) '' X) fun y => ∃ x ∈ X, p x ∧ u.1 *ᵥ x = y := by
  obtain ⟨G, m, n, a, b, c⟩ := h
  refine ⟨_, _, (v838904.v957874 u⁻¹).w346953 one_pos n, a.aeval _ (v838904.v957874 u⁻¹).hom, by omega, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  rw [v838904.w339930, v838904.w760741, mulVec_mulVec, u.inv_mul, one_mulVec] at z
  exact ⟨x, y, c x y z, rfl⟩
theorem v463102 (h : f.v006515 X X) (e0 : 0 < e) (s s' : K →+* L) {γ : Fin (N + 1) → v514832 L N} (a : ∀ i, (γ i).IsHomogeneous m)
    (o : w932892 k X fun x => ∃ a : L, a ≠ 0 ∧ ∀ i, eval (s ∘ x) (γ i) = a * s' (x i))
    (g : v893965 (2 * (e * m) + (k + e * k)) X) (i j) : bind₁ (fun l => map s (f.F l)) (γ i) * bind₁ γ (map s' (f.F j)) =
      bind₁ (fun l => map s (f.F l)) (γ j) * bind₁ γ (map s' (f.F i)) := by
  have b := fun i j => ((a i).aeval _ (f.map s).hom).mul (((f.map s').hom j).aeval _ a)
  refine sub_eq_zero.1 (w023851.1 ((w611470 s).2 (g.v003453 (o.v873474 (h.pull e0 o)))) _ _ ((b i j).sub (b j i))
    (by rw [mul_comm m, two_mul]) ?_)
  rintro _ ⟨x, ⟨-, ⟨t, -, u⟩, c, c0, -, t', -, u'⟩, rfl⟩
  have v : ∀ i, s c ^ m * eval (s ∘ x) (bind₁ (fun l => map s (f.F l)) (γ i)) = t' * (s' c * s' (f.v089970 x i)) := fun i => by
    rw [← map_mul, ← smul_eq_mul c, ← Pi.smul_apply, ← u', w979088, ← v565175 (a i)]
    congr 2
    exact funext fun l => (congrArg (s c * ·) (w011741 _ _ _)).trans (map_mul s _ _).symm
  have w : ∀ i, eval (s ∘ x) (bind₁ γ (map s' (f.F i))) = t ^ e * s' (f.v089970 x i) := fun i => by
    rw [w979088, show (fun i => eval (s ∘ x) (γ i)) = t • s' ∘ x from funext u, v565175 ((f.hom i).map s'), w011741]
    rfl
  refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero m ((map_ne_zero s).2 c0))
  rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, v, v, w, w]
  ring
theorem Frame.v343061 {ι : Type} {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (s s' : ι → K →+* L)
    (A : ι → GL (Fin (N + 1)) L) (a : ∀ p, ∀ x ∈ X, ∃ c : L, (A p).1 *ᵥ (s p ∘ x) = c • s' p ∘ x) {x} (b : x ∈ X)
    (x0 : x ≠ 0) : ∃ (c : K) (y : v954643 K N), c ≠ 0 ∧ u.1 *ᵥ x = c • y ∧ ∀ i p, s p (y i) = s' p (y i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (v838904.w760741 u x ▸ (v838904.v957874 u).w928304 x0)
  replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
  refine ⟨_, _, hi, (smul_inv_smul₀ hi _).symm, fun j p => ?_⟩
  have m : ∀ (s : K →+* L) x, s ∘ (u.1 *ᵥ x) = (u.map s).1 *ᵥ (s ∘ x) := fun s x => funext (s.map_mulVec _ x)
  have k : ∀ y ∈ (u.1 *ᵥ ·) '' X, ∃ c : L, (u.map (s' p) * A p * (u.map (s p))⁻¹).1 *ᵥ (s p ∘ y) = c • s' p ∘ y := by
    rintro _ ⟨x, y, rfl⟩
    refine (a p x y).imp fun c w => ?_
    rw [m, m, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, w, mulVec_smul]
  obtain ⟨t, ht⟩ := h.v900797 _ _ k
  obtain ⟨c, w⟩ := k _ ⟨x, b, rfl⟩
  have t0 : t ≠ 0 := fun z => Units.ne_zero _ (ht.trans (by rw [z, zero_smul]))
  rw [ht, smul_mulVec, one_mulVec] at w
  replace w : ∀ i, t * s p ((u.1 *ᵥ x) i) = c * s' p ((u.1 *ᵥ x) i) := congrFun w
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, map_div₀, map_div₀, ← mul_div_mul_left _ _ t0, w, w,
    mul_div_mul_left _ _ (left_ne_zero_of_mul (w i ▸ mul_ne_zero t0 ((map_ne_zero _).2 hi)))]
variable [NumberField K]
theorem w774702 (e2 : 2 ≤ e) {C : ℝ} (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.v089970 z) + C) : w135607 C (v747052 f) := by
  rintro x ⟨a, i, j, c, b, d⟩
  refine ⟨a, not_lt.1 fun n => ?_⟩
  have z : ∀ n, f.v089970^[n] x ≠ 0 := fun n => v838904.w030919 f n x ▸ v838904.w928304 _ a
  have s : ∀ n, C < ht (f.v089970^[n] x) → ht (f.v089970^[n] x) < ht (f.v089970^[n + 1] x) := fun n w => by
    rw [Function.iterate_succ_apply']
    linarith [h _ (z n), mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ e by exact_mod_cast e2)
      (show 0 ≤ ht (f.v089970^[n] x) from w779849 _)]
  refine (strictMono_nat_of_lt_succ (fun k => s k (k.rec n fun k w => w.trans (s k w))) b).ne' ?_
  exact (congrArg ht d).trans (w406690 _ fun w => z j (by rw [d, w, zero_smul]))
theorem w361567 (e2 : 2 ≤ e) : ∃ U : ℕ, w135607 U (v747052 f) := by
  obtain ⟨C, h⟩ := E291425.w338935 f.F e f.hom f.w458269
  obtain ⟨U, hU⟩ := exists_nat_ge (C / finrank ℚ K)
  refine ⟨U, w774702 e2 fun z _ => le_trans ?_ (add_le_add_right hU _)⟩
  rw [ht, ht, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) (v778051 K).le
theorem v092244 (e2 : 2 ≤ e) {V : ℝ} (o : w932892 k (v747052 f) fun x => ht x ≤ V)
    (g : v893965 (2 * (w901613.X.w841755 N e + e) + (k + e * k)) (v747052 f)) : w135607 (w220534 N (w901613.X.w841755 N e + e) * (V + 1)) (v747052 f) :=
  w774702 e2 fun _ => w268343 (Y := {x ∈ v747052 f | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := w901613.X.w626225 f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩)
    (fun _ a => a.2.2) (g.v003453 (o.v873474 (w177424.pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩) fun _ a => ⟨a.1.1, a.2⟩
end

theorem w184194 : w729678 := by
  intro arch ⟨L, k, c, desc⟩ lin w641148 δ w196474
  obtain ⟨w929975, arch⟩ := arch 2 one_le_two
  obtain ⟨w809109, κ, lin⟩ := lin δ w196474
  obtain ⟨C, hC⟩ : ∃ C, C = w220534 2 (w901613.X.w841755 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨t, w641148⟩ := w641148 (650 * (C + 1))⁻¹ (by positivity)
  obtain ⟨b, w641148⟩ := w641148 (δ ^ t) (Nat.lt_pow_self w196474).le
  obtain ⟨w, hw⟩ : ∃ w, w = c + b + b * c + 2 * C + 4 + w929975 + w809109 + κ + 2 * δ ^ t + 2 * (w901613.X.w841755 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k + 4 + (1 + (k + 2) * w929975) := ⟨_, rfl⟩
  refine ⟨(δ * w) ^ E, w * E, fun K _ _ f₀ => ?_⟩
  classical
  suffices ¬ v893965 ((δ * w) ^ E * finrank ℚ K ^ (w * E)) (v747052 f₀.v207258) from
    let ⟨G, m, a, b, c, d⟩ := not_not.1 this
    ⟨G, m, a, b, c, fun x y z => by_contra (d x ⟨y, z⟩)⟩
  intro g
  have ex : ∃ (U : ℕ) (u : GL (Fin 3) K), w135607 U ((u.1 *ᵥ ·) '' v747052 f₀.v207258) :=
    (w361567 w196474).imp fun U h => ⟨1, w047900 (f := f₀.v207258) 1 ▸ h⟩
  obtain ⟨u₀, lo⟩ := Nat.find_spec ex
  have w544947 : ∀ (u v : GL (Fin 3) K) (V : ℕ), w135607 V ((v.1 *ᵥ ·) '' ((u.1 *ᵥ ·) '' ((u₀.1 *ᵥ ·) '' v747052 f₀.v207258))) →
      Nat.find ex ≤ V := fun u v V h => Nat.find_min' ex ⟨v * (u * u₀), by
    simpa only [Set.image_image, mulVec_mulVec, Units.val_mul] using h⟩
  replace g := g.v957874 u₀
  generalize Nat.find ex = U at lo w544947
  rw [← w047900] at lo w544947 g
  generalize f₀.v207258.conj u₀ u₀ = f at lo w544947 g
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨a, a1, a2⟩ : ∃ a, w * finrank ℚ K ^ w ≤ δ ^ a ∧ δ ^ a ≤ δ * (w * finrank ℚ K ^ w) :=
    ⟨_, (Nat.lt_pow_succ_log_self w196474 _).le, (pow_succ' _ _).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by rw [hw]; positivity)))⟩
  have le : ∀ x y, x ≤ w → y ≤ w → x * finrank ℚ K ^ y ≤ δ ^ a := fun x y p q =>
    (Nat.mul_le_mul p (Nat.pow_le_pow_right d1 q)).trans a1
  have w944057 : w ≤ δ ^ a := by simpa using le w 0 le_rfl w.zero_le
  have F : ∃ F : v838904 K 2 (δ ^ a), F.v006515 (v747052 f) (v747052 f) := ⟨_, w776200 a⟩
  have F' : ∃ F : v838904 K 2 ((δ ^ a) ^ (k + 2)), F.v006515 (v747052 f) (v747052 f) := pow_mul δ a _ ▸ ⟨_, w776200 _⟩
  generalize δ ^ a = W at *
  obtain ⟨F, hF⟩ := F
  have w352017 : 1 ≤ W := by omega
  replace g : ∀ n, n ≤ W ^ E → v893965 n (v747052 f) := fun n h => g.mono (h.trans ((Nat.pow_le_pow_left a2 E).trans_eq
    (by rw [← mul_assoc, mul_pow, pow_mul]))) subset_rfl
  have up : ∀ x i, x ≤ W → x * W ^ i ≤ W ^ (i + 1) := fun x i h => (Nat.mul_le_mul_right _ h).trans_eq (pow_succ' _ _).symm
  rcases le_total U (W ^ (k + 1)) with hU | hU
  · obtain ⟨F', hF'⟩ := F'
    have lo' : w135607 (W ^ (k + 1) : ℕ) (v747052 f) := fun x y => ⟨(lo x y).1, (lo x y).2.trans (Nat.cast_le.2 hU)⟩
    refine arch K _ F' _ _ _ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ w352017)) ?_ hF' lo' lo' (g _ ?_)
    · exact_mod_cast up _ _ (by simpa using le w929975 1 (by omega) (by omega))
    · rw [← pow_mul]
      exact (up _ _ (by omega)).trans (Nat.pow_le_pow_right w352017 (by omega))
  have p0 : W ≤ W ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero W
  have p1 := up 4 k (by omega)
  have p2 := up 4 (k + 1) (by omega)
  have w042049 := up 4 (k + 1 + 1) (by omega)
  have w182631 := (up 4 (k + 1 + 1 + 1) (by omega)).trans (Nat.pow_le_pow_right w352017 (show _ ≤ E by omega))
  obtain ⟨w385834, t1, t2⟩ := desc K W U _ (fun _ => F) (fun _ => v747052 f) (le c c (by omega) (by omega))
    (by exact_mod_cast (show W ^ k ≤ U by omega)) (fun _ _ => ⟨le_rfl, Nat.le_self_pow two_ne_zero W, hF⟩) fun _ _ => lo
  replace lin := (lin K ⟨f.F, f.hom, f.w458269⟩).resolve_left (not_not.2 (g _ ((le w809109 κ (by omega) (by omega)).trans
    (by omega))))
  have : ∀ p : {p : (K →+* w687479) × (K →+* w687479) // w385834 p.1 p.2}, ∃ A : GL (Fin 3) w687479,
      w932892 (W ^ k) (v747052 f) fun x => ∃ c : w687479, A.1 *ᵥ (p.1.1 ∘ x) = c • p.1.2 ∘ x := fun p => by
    obtain ⟨γ, r, o⟩ := t2 _ _ p.2
    obtain ⟨A, h, e⟩ := lin _ _ _ γ r (by
      obtain ⟨m, -, -, -, m1, w066881, -⟩ := r
      have := up δ k (by omega)
      have := Nat.mul_le_mul_left δ m1
      exact v463102 w177424 (by omega) _ _ w066881 o (g _ (by omega)))
    refine ⟨A, o.mono le_rfl subset_rfl fun x y ⟨r, w575353, z⟩ => ?_⟩
    replace z : ∀ i, eval (p.1.1 ∘ x) h * (A.1 *ᵥ (p.1.1 ∘ x)) i = r * p.1.2 (x i) := fun i => by
      rw [← z, e, map_mul, ← v838904.w760741]; rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.1
    exact ⟨_ * r, funext fun j => ((eq_inv_mul_iff_mul_eq₀ (left_ne_zero_of_mul (z i ▸ mul_ne_zero w575353
      ((map_ne_zero _).2 hi)))).2 (z j)).trans (mul_assoc _ _ _).symm⟩
  choose A hA using this
  have w802905 := (w932892.all Finset.univ fun p _ => hA p).mono (up _ k ((Fintype.card_subtype_le _).trans (by
    simpa [sq, NumberField.Embeddings.card] using le 1 2 (by omega) (by omega)))) subset_rfl fun x _ h p => h p (Finset.mem_univ p)
  obtain ⟨u, fr⟩ := w136555 ((g _ (by omega)).v003453 w802905)
  let K₁ : IntermediateField ℚ K := (⨅ p : {p : (K →+* w687479) × (K →+* w687479) // w385834 p.1 p.2},
    p.1.1.eqLocusField p.1.2).toIntermediateField fun q => Subfield.mem_iInf.2 fun p => by
      simp [RingHom.mem_eqLocusField]
  replace t1 := t1 K₁ fun σ σ' h x y => Subfield.mem_iInf.1 y ⟨(σ, σ'), h⟩
  have w538570 : w932892 (W ^ (k + 1)) (v747052 (f.conj u u)) fun x => ∃ (c : K) (y : v954643 K₁ 2), c ≠ 0 ∧ x = c • algebraMap K₁ K ∘ y :=
    (w802905.v957874 u).mono le_rfl (w047900 u).le (by
      rintro _ - ⟨x, y, z, rfl⟩
      obtain ⟨c, v, c0, e, h⟩ := fr.v343061 _ _ A (fun p x h => h.2 p) ⟨y, z⟩ y.1
      exact ⟨c, fun i => ⟨v i, Subfield.mem_iInf.2 (h i)⟩, c0, e⟩)
  have w383021 : (2 * C + 4 : ℝ) ≤ U := by exact_mod_cast (show 2 * C + 4 ≤ U by omega)
  have C0 := C.cast_nonneg (α := ℝ)
  have lo' : w135607 (325 * U) (v747052 (f.conj u u)) := fun x y => ⟨y.1, by
    obtain ⟨x, z, rfl⟩ := (w047900 u).le y
    have := w544538 fr (fun x y => lo x y.1) x
    norm_num at this
    linarith [(lo x z).2]⟩
  replace g := fun n h => (g n h).v957874 u
  replace w544947 := w544947 u
  rw [← w047900] at g w544947
  generalize f.conj u u = f' at *
  generalize algebraMap K₁ K = ι at w538570
  have w396367 : finrank ℚ K₁ ≤ finrank ℚ K := LinearMap.finrank_le_finrank_of_injective (f := K₁.val.toLinearMap)
    K₁.val.injective
  have s1 := up (δ ^ t) (k + 1) (by omega)
  obtain ⟨Φ, r, w575353, hΦ⟩ := (f'.v480059 t).v478784 ι (X := {y | ∃ (c : K) (z : v954643 K₁ 2), (f'.v480059 t).v089970 (ι ∘ y) = c • ι ∘ z})
    ((w611470 ι).1 (((g _ (by omega)).v003453 (w538570.v873474 ((w776200 t).pull (by positivity) w538570))).smul (by
      rintro _ ⟨-, ⟨c, y, c0, rfl⟩, c', c1, -, c'', z, -, e⟩
      rw [v838904.w744018, smul_smul, ← eq_inv_smul_iff₀ (mul_ne_zero c1 (pow_ne_zero _ c0)), smul_smul] at e
      exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨_, z, e⟩, (inv_smul_smul₀ c0 _).symm⟩))) fun _ h => h
  have lo₁ : w135607 (325 * U) {y | ι ∘ y ∈ v747052 f'} := fun y h =>
    ⟨fun z => h.1 (by rw [z]; exact funext fun _ => map_zero ι), (w540021 ι y).symm.trans_le (lo' _ h).2⟩
  obtain ⟨v, G, m, n, g1, g2, w731638⟩ := w641148 K₁ Φ _ _ _ (by
      have w492572 : (0 : ℝ) < W := by exact_mod_cast w352017
      have w087246 : (b * finrank ℚ K₁ ^ b : ℝ) ≤ b * finrank ℚ K ^ b := by gcongr
      have w105579 : (b * finrank ℚ K ^ b : ℝ) ≤ U := by exact_mod_cast (le b b (by omega) (by omega)).trans (p0.trans hU)
      have w358612 : (b * finrank ℚ K ^ b * (c * finrank ℚ K ^ c) : ℝ) ≤ W := by
        rw [mul_mul_mul_comm, ← pow_add]; exact_mod_cast le (b * c) (b + c) (by omega) (by omega)
      have w862949 : (W * W ^ k : ℝ) ≤ U := by rw [← pow_succ']; exact_mod_cast hU
      refine (mul_le_mul_of_nonneg_left (add_le_add_right t1 1) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right w087246 (by positivity)).trans ?_)
      rw [mul_add, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right w358612 (show (0 : ℝ) ≤ U / W + W ^ k by positivity), mul_div_cancel₀ (U : ℝ) w492572.ne'])
    (fun y h => ⟨1, one_ne_zero, by
      change ι ∘ _ ∈ v747052 f'
      convert w676732 w575353 _ (w370264 t _ h) using 1
      rw [one_smul]
      exact funext fun i => (w011741 _ _ _).symm.trans (by rw [hΦ, map_mul, eval_C]; rfl)⟩) lo₁ lo₁
  have w179563 : w932892 (W ^ (k + 1 + 1)) (v747052 (f'.conj (v.map ι) (v.map ι))) fun x => ht x ≤ (650 * (C + 1 : ℝ))⁻¹ * (325 * U) :=
    ((w538570.v873474 (q := fun x => eval x (map ι G) ≠ 0) ⟨_, m, (map_ne_zero_iff _ (map_injective ι ι.injective)).2 n,
      g1.map ι, g2, fun _ _ => id⟩).v957874 (v.map ι)).mono (by omega) (w047900 _).le (by
      rintro _ - ⟨_, h, ⟨⟨c, y, c0, rfl⟩, z⟩, rfl⟩
      rw [v565175 (g1.map ι), w011741] at z
      rw [mulVec_smul, w711638, w406690 _ c0, ← show ι ∘ (v.1 *ᵥ y) = (v.map ι).1 *ᵥ (ι ∘ y) from
        funext (ι.map_mulVec _ y), w540021]
      exact w731638 y (inv_smul_smul₀ c0 (ι ∘ y) ▸ w676732 (inv_ne_zero c0) _ h :) ((map_ne_zero ι).1 (right_ne_zero_of_mul z)))
  have s2 := up δ (k + 1 + 1) (by omega)
  have := v092244 w196474 w179563 (w047900 (f := f') (v.map ι) ▸ (g _ (by omega)).v957874 _)
  rw [w047900, ← hC] at this
  have := w544947 _ (U - 1) fun x y => ⟨(this x y).1, (this x y).2.trans (by
    have : C * ((650 * (C + 1 : ℝ))⁻¹ * (325 * U)) ≤ U / 2 := by
      rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [Nat.cast_pred (by omega)]
    linarith)⟩
  omega

theorem w746441 : w101062 := by
  intro w138154 ch sl δ w196474
  obtain ⟨c₁, κ, w138154⟩ := w138154 δ w196474
  obtain ⟨q, c₂, ch⟩ := ch δ w196474
  obtain ⟨lam, c₃, l1, sl⟩ := sl q
  refine ⟨c₂ * (c₁ + c₃ + 1) ^ c₂, (κ + c₃) * c₂, fun K _ _ f S h => not_lt.1 fun n => ?_⟩
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨G, m, a, b, c, d⟩ := w138154 K f
  obtain ⟨H₀, hH⟩ := ch K f _ (c₃ * finrank ℚ K ^ c₃) S (not_not.2 ⟨G, m, a, b, c, fun x y z => z (d x y.1 y.2)⟩) h
    (lt_of_le_of_lt (by
      rw [mul_assoc, pow_mul, ← mul_pow, add_mul, add_mul, one_mul]
      gcongr
      exacts [Nat.le_add_right _ _, Nat.le_add_left _ _, Nat.one_le_pow _ _ d1]) n)
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (c₃ * (finrank ℚ K : ℝ) ^ c₃ * max H₀ 1) l1
  obtain ⟨C, hC⟩ := hH T
  obtain ⟨H, -, h1, h2, -⟩ := sl K T C _ (le_max_right H₀ 1) fun ν a x y =>
    ⟨(hC ν a x y).1, (hC ν a x y).2.trans (le_max_left _ _)⟩
  exact (h2.trans_lt hT).not_ge (le_mul_of_one_le_left (by positivity) h1)

end w901613
