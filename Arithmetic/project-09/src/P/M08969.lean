module
public import P.M12791
public import P.M99553
public import P.M35996
public import P.M76217

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w564828.v786994
open w439130.V.w564828.v131027 (v485645 w110534)
open w439130.v262029.w374723.w374404 (w722807 w835024 v939105 v854966 v511997 v767216 v122144)
open Fintype (card)

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : w854558 g y x) : w854558 h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans hgh, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩, he⟩

private theorem w730633 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem w594278 {X : w289150} {g h e e' : ℕ} {J : ℝ} (hgh : g ≤ h) (he : e' ≤ e)
    (hX : X.w131981 g e J) : X.w131981 h e' J := by
  obtain ⟨hS, hT, w285604, hG⟩ := hX
  have w513829 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) w285604.1
  have w228127 : (g : ℝ) ≤ h := Nat.cast_le.2 hgh
  have w681963 : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  unfold w289150.v074912 at hS
  refine ⟨?_, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right w228127 w513829),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right w228127 w513829)⟩,
    ⟨w681963.trans w285604.1, fun k => le_trans (mul_le_mul_of_nonneg_right w681963 (w730633 _)) (w285604.2 k)⟩,
    fun f hf => hG f (w968506 he hf)⟩
  exact ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hgh, fun j => w968506 hgh (hS.size.1 j),
    fun l => w968506 hgh (hS.size.2.1 l), fun i => w968506 hgh (hS.size.2.2 i)⟩

private theorem w482251 (expansion : w306177) (X : w289150) {κ : Type} [Fintype κ]
    [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} (h0 : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hli : LinearIndependent X.K v) :
    ∃ σ : κ → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix κ (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have w908846 : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcj : ∀ j, ∑ a, c a * v a (X.T j) = 0 := fun j => by
      have := congrFun hc j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, c a • v a) = 0 := by
      have w918091 : ∀ x ∈ X.κ, (∑ a, c a • v a) x = 0 := fun x hx => by
        rw [w439130.V.w564828.v131027.v262492.w910200]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, h0 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ w918091]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [w439130.V.w564828.v131027.v262492.w910200]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [hcj j, zero_smul]
    exact Fintype.linearIndependent_iff.1 hli c hE
  have hr : V.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card w908846]
  obtain ⟨ι', p, hp, w477261, w382661⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : card ι' = card κ := by
    rw [← finrank_span_eq_card w382661, w477261, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : κ ≃ ι' := (Fintype.equivOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (w382661.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

private def w464690 (X : w289150) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

private def w739640 (X : w289150) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

private theorem w800987 (X : w289150) {g : ℕ} {Φ : Finset X.K} (hΦ : X.w302273 g Φ) (m : Fin 3)
    (j : Fin X.s) : w464690 X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2.2 j).1
  | 1 => exact (hΦ.2.2 j).2.1
  | 2 => exact (hΦ.2.2 j).2.2

private theorem w796735 (X : w289150) {g : ℕ} {Φ : Finset X.K} (hΦ : X.w302273 g Φ) (m : Fin 3)
    (j : Fin X.s) : w739640 X m j ≠ 0 := by
  have h0 := hΦ.2.1 _ (hΦ.2.2 j).1
  have h1 := hΦ.2.1 _ (hΦ.2.2 j).2.1
  have h2 := hΦ.2.1 _ (hΦ.2.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

private theorem w170117 (X : w289150) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (w464690 X m j) / w464690 X m j = w739640 X m j * d (X.T j) := by
  match m with
  | 0 => simp [w464690, w739640, div_eq_inv_mul]
  | 1 => simp [w464690, w739640, div_eq_inv_mul]
  | 2 =>
    simp only [w464690, w739640, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

private theorem w566426 (X : w289150) {g : ℕ} {Φ : Finset X.K} (hΦ : X.w302273 g Φ) {κ : Type}
    [Fintype κ] [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} {σ : κ → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : κ → Fin 3) :
    w693344 v (fun k => w464690 X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (w464690 X (ch k) (σ k)) / w464690 X (ch k) (σ k)) =
      Matrix.of fun a k => w739640 X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact w170117 X (v a) _ _
  rw [w693344, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => w796735 X hΦ _ _) hσ

private theorem w980641 (X : w289150) (E : Finset Nat.Primes) (w : Option Nat.Primes) (j : Fin X.s)
    (h1 : X.z.val (1 + X.T j) = 1 + X.z.val (X.T j))
    (h2 : X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹) :
    ∃ m : Fin 3, X.w806907 E w (w464690 X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases w439130.V.w564828.v131027.v262492.w965452 q (X.z.val (X.T j)) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [w440787, w464690, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [w440787, w464690, h1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [w440787, w464690, h2, h']

open Classical in
private def w688149 (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) (F : κ → Φ) : ℝ :=
  w440787 w (if ∀ k, X.w806907 E w (F k) then X.z.val (w693344 v fun k => (F k : X.K)) else 0)

open Classical in
private theorem w038607 (w683356 : w110534) (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    [Fintype κ] [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes)
    (hA : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A) :
    X.w497895 E Φ v w = ⨆ F : κ → Φ, w688149 X E Φ v w F := by
  simp only [w289150.w497895, v542752]
  refine iSup_congr fun F => ?_
  rw [w683356.1, w688149]
  congr 1
  split_ifs with h
  · rw [w693344, w722807 X.z (Matrix.of fun a k => v a (F k) / F k) (fun a k => hA a _ (F k).2),
      ← Matrix.det_transpose (Matrix.map _ _)]
    congr 1
    ext b a
    simp [h b, w289150.row]
  · obtain ⟨b, hb⟩ := not_forall.1 h
    exact Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]

private theorem w643846 (w683356 : w110534) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ w440787 w x := by
  rw [← w683356.1]
  exact AbsoluteValue.nonneg _ _

private theorem w489643 (w683356 : w110534) (w : Option Nat.Primes) (x y : ℚ) :
    w440787 w (x * y) = w440787 w x * w440787 w y := by
  rw [← w683356.1, ← w683356.1, ← w683356.1, map_mul]

private theorem w349220 (w683356 : w110534) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < w440787 w x := by
  rw [← w683356.1]
  exact (v485645 w).pos hx

private theorem w554335 (w683356 : w110534) (w : Option Nat.Primes) : w440787 w 0 = 0 := by
  rw [← w683356.1]
  exact map_zero _

private theorem w814813 (w683356 : w110534) (expansion : w306177) {G G' : ℕ → ℕ}
    (w633919 : Lift G G') (sizes : v074912.v602443 G) (values : w189488 G) (w406510 : w857359 G) (X : w289150)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (J : ℝ) (hX : X.w131981 g (G' g) J) (hΦ : X.w302273 g Φ)
    (w573381 : X.w026923 g v) :
    (∀ f : κ → X.K, (∀ k, f k ∈ Φ) → w693344 v f ∈ X.z.A) ∧
    (∀ w, 0 < X.w497895 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k)) ∧ w693344 v f ≠ 0 ∧
        X.w497895 E Φ v w = w440787 w (X.z.val (w693344 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k)) → w440787 w (X.z.val (w693344 v f)) ≤
        X.w497895 E Φ v w) ∧
    (Function.support fun w => Real.log (X.w497895 E Φ v w)).Finite ∧ |X.w907786 E Φ v| ≤ G' g * J := by
  classical
  have hG : w767388 G := w633919.1
  have w513829 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hX.2.2.1.1
  have hS : v686540 g X.tov386368 X.y X.c X.w := hX.1
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have w826264 : card κ ≤ X.s := (w406510 X g κ v hX.1 w573381).1
  let B : w198150 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have hentry : ∀ a, ∀ f ∈ Φ, w854558 (G^[3] g) X.y (v a f / f) := by
    intro a f hf
    have w029106 : w854558 g X.y f := hΦ.1.2 f hf
    have hf1 : w854558 (G g) X.y f := w968506 (hG.v269580 g).le w029106
    have hd : w854558 (G g) X.y (v a f) := (w406510 X g κ v hX.1 w573381).2.1 a f w029106
    have hi : w854558 (G (G g)) X.y f⁻¹ := (sizes.1 B (G g) f f hf1 hf1).2.2.2.1
    have hd' : w854558 (G (G g)) X.y (v a f) := w968506 (hG.v269580 _).le hd
    rw [div_eq_mul_inv]
    exact (sizes.1 B (G (G g)) (v a f) f⁻¹ hd' hi).2.1
  have w719184 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → w854558 (G^[4] g) X.y (w693344 v f) := fun f hf =>
    (sizes.2.1 B (G^[3] g) κ).2 (Matrix.of fun a k => v a (f k) / f k)
      ((w826264.trans hsg).trans (hG.w016201 3 g)) fun a k => hentry a (f k) (hf k)
  have w207513 : ∀ x, ∀ i ≤ 99, w854558 (G^[i] g) X.y x → x ∈ X.z.A := fun x i hi hx =>
    hX.2.2.2 x (w968506 (w633919.le le_rfl hi) hx)
  have w230041 : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A := fun a f hf =>
    w207513 _ 3 (by norm_num) (hentry a f hf)
  have w219721 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → w693344 v f ∈ X.z.A := fun f hf =>
    w207513 _ 4 (by norm_num) (w719184 f hf)
  have w941003 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have w262821 : X.w131981 (G^[4] g) (G (G^[4] g)) J :=
    w594278 (hG.w016201 4 g) (w633919.le (le_of_eq w941003) (by norm_num)) hX
  have w107972 := (values X (G^[4] g) J).2 w262821
  have hT : ∀ j, X.z.val (1 + X.T j) = 1 + X.z.val (X.T j) ∧
      X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹ := fun j => by
    have w146135 := X.mem.2.2 j
    have w404670 : X.z.val (X.T j) ≠ 0 :=
      (w107972 _ (w968506 (hG.w016201 4 g) (hΦ.1.2 _ (hΦ.2.2 j).1))).1 (hΦ.2.1 _ (hΦ.2.2 j).1)
    obtain ⟨w050955, hiv⟩ := v122144 X.z X.isLocal w146135 w404670
    refine ⟨by rw [v854966 X.z X.z.A.one_mem w146135, v511997], ?_⟩
    rw [v854966 X.z X.z.A.one_mem w050955, v511997, hiv]
  obtain ⟨σ, hσ⟩ := w482251 expansion X w573381.1 w573381.2.1
  have hpos : ∀ w, ∃ F : κ → Φ, (∀ k, X.w806907 E w (F k)) ∧
      X.z.val (w693344 v fun k => (F k : X.K)) ≠ 0 := fun w => by
    choose m hm using fun j => w980641 X E w j (hT j).1 (hT j).2
    have hf : ∀ k, w464690 X (m (σ k)) (σ k) ∈ Φ := fun k => w800987 X hΦ _ _
    exact ⟨fun k => ⟨w464690 X (m (σ k)) (σ k), hf k⟩, fun k => hm _,
      (w107972 _ (w719184 _ hf)).1 (w566426 X hΦ hσ fun k => m (σ k))⟩
  have hvol := fun w => w038607 w683356 X E Φ v w w230041
  have hbdd : ∀ w, BddAbove (Set.range (w688149 X E Φ v w)) := fun w => (Set.finite_range _).bddAbove
  have w159613 : ∀ w (F : κ → Φ), (∀ k, X.w806907 E w (F k)) →
      w688149 X E Φ v w F = w440787 w (X.z.val (w693344 v fun k => (F k : X.K))) := fun w F h => by
    simp only [w688149, h, implies_true, ↓reduceIte]
  have hlocal : ∀ w, 0 < X.w497895 E Φ v w ∧ ∃ F : κ → Φ, (∀ k, X.w806907 E w (F k)) ∧
      X.z.val (w693344 v fun k => (F k : X.K)) ≠ 0 ∧
      X.w497895 E Φ v w = w440787 w (X.z.val (w693344 v fun k => (F k : X.K))) := fun w => by
    obtain ⟨F₀, hF₀, w931637⟩ := hpos w
    have hlt : 0 < X.w497895 E Φ v w := by
      rw [hvol w]
      exact lt_of_lt_of_le (by rw [w159613 w F₀ hF₀]; exact w349220 w683356 w w931637) (le_ciSup (hbdd w) F₀)
    refine ⟨hlt, ?_⟩
    have : Nonempty (κ → Φ) := ⟨F₀⟩
    obtain ⟨F, hF⟩ := exists_eq_ciSup_of_finite (f := w688149 X E Φ v w)
    have w599514 : X.w497895 E Φ v w = w688149 X E Φ v w F := by rw [hvol w, hF]
    have hFa : ∀ k, X.w806907 E w (F k) := by
      by_contra hn
      have h0 : w688149 X E Φ v w F = 0 := by simp only [w688149, hn, ↓reduceIte, w554335 w683356]
      rw [w599514, h0] at hlt
      exact lt_irrefl _ hlt
    refine ⟨F, hFa, fun h0 => ?_, by rw [w599514, w159613 w F hFa]⟩
    rw [w599514, w159613 w F hFa, h0, w554335 w683356] at hlt
    exact lt_irrefl _ hlt
  have w679396 : ∀ w, 0 < X.w497895 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k)) ∧
      w693344 v f ≠ 0 ∧ X.w497895 E Φ v w = w440787 w (X.z.val (w693344 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k)) → w440787 w (X.z.val (w693344 v f)) ≤
        X.w497895 E Φ v w := fun w => by
    obtain ⟨hlt, F, hFa, hF0, w599514⟩ := hlocal w
    refine ⟨hlt, ⟨fun k => F k, fun k => ⟨(F k).2, hFa k⟩, fun h0 => hF0 (by rw [h0, v767216]), w599514⟩, ?_⟩
    intro f hf
    rw [hvol w]
    refine le_ciSup_of_le (hbdd w) (fun k => ⟨f k, (hf k).1⟩) ?_
    rw [w159613 w _ fun k => (hf k).2]
  let N : Finset (κ → Φ) := Finset.univ.filter fun F => X.z.val (w693344 v fun k => (F k : X.K)) ≠ 0
  obtain ⟨hfin, hsum, hbound⟩ := w439130.V.w564828.v131027.v262492.w958651 N
    (fun w => X.w497895 E Φ v w) (fun _ => 1) (fun w => X.w497895 E Φ v w)
    (fun F w => w440787 w (X.z.val (w693344 v fun k => (F k : X.K))))
    (fun F => 2 * ht (X.z.val (w693344 v fun k => (F k : X.K))))
    (fun w => (one_mul _).symm) (fun _ => one_pos) (fun w => (hlocal w).1)
    (fun w => by
      obtain ⟨-, F, -, hF0, w599514⟩ := hlocal w
      exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF0⟩, w599514⟩)
    (by simp) (by simp)
    (fun F hF => (w683356.2.2 _ (Finset.mem_filter.1 hF).2).1)
    (fun F hF => (w683356.2.2 _ (Finset.mem_filter.1 hF).2).2.2)
  refine ⟨w219721, w679396, hfin, ?_⟩
  have hx : card (κ → Φ) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_coe]
    exact hG.v049081 (i := 0) hΦ.1.1 (w826264.trans hsg)
  have h2 : 2 ≤ G^[5] g := by have := hG.w877084 5 g; omega
  have w728137 : card (κ → Φ) * (2 * G^[5] g) ≤ G' g :=
    w633919.le (hG.v904578 (i := 6) (hG.up hx (by norm_num)) (hG.v904578 (i := 5) h2 le_rfl)) (by norm_num)
  have w774704 : ∀ F ∈ N, 2 * ht (X.z.val (w693344 v fun k => (F k : X.K))) ≤ 2 * ((G^[5] g : ℕ) * J) := by
    intro F _
    have := (w107972 _ (w719184 _ fun k => (F k).2)).2.1
    rw [w941003] at this
    linarith
  calc |X.w907786 E Φ v| = |∑ᶠ w, Real.log (X.w497895 E Φ v w)| := rfl
    _ ≤ ∑ F ∈ N, 2 * ht (X.z.val (w693344 v fun k => (F k : X.K))) := hbound
    _ ≤ ∑ F ∈ N, 2 * ((G^[5] g : ℕ) * J) := Finset.sum_le_sum w774704
    _ = N.card * (2 * ((G^[5] g : ℕ) * J)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ card (κ → Φ) * (2 * ((G^[5] g : ℕ) * J)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ N)
    _ = ((card (κ → Φ) * (2 * G^[5] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast w728137) w513829

private theorem w206029 {K : Type} [Field K] [CharZero K] {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (u : κ' → Derivation ℚ K K) (v : κ → Derivation ℚ K K) (e : κ' ≃ κ)
    (C : κ' → κ → K) (hC : ∀ a', ∑ a, C a' a • v a = u a') (f : κ' → K) :
    w693344 u f = (Matrix.of fun a' b' => C a' (e b')).det * w693344 v (f ∘ e.symm) := by
  have hM : (Matrix.of fun a' i => u a' (f i) / f i) =
      (Matrix.of fun a' b' => C a' (e b')) * Matrix.of fun b' i => v (e b') (f i) / f i := by
    ext a' i
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← hC a', w439130.V.w564828.v131027.v262492.w910200, Finset.sum_div]
    refine (Fintype.sum_equiv e _ _ fun b' => ?_).symm
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  have hN : (Matrix.of fun b' i => v (e b') (f i) / f i).det = w693344 v (f ∘ e.symm) := by
    rw [w693344, ← Matrix.det_submatrix_equiv_self e.symm (Matrix.of fun b' i => v (e b') (f i) / f i)]
    congr 1
    ext a k
    simp
  rw [w693344, hM, Matrix.det_mul, hN]

private theorem w204477 (w683356 : w110534) (expansion : w306177) {G G' : ℕ → ℕ}
    (w633919 : Lift G G') (sizes : v074912.v602443 G) (values : w189488 G) (w406510 : w857359 G) (X : w289150)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (u : κ' → Derivation ℚ X.K X.K) (J : ℝ)
    (hX : X.w131981 g (G' g) J) (hΦ : X.w302273 g Φ) (w573381 : X.w026923 g v) (hu : X.w026923 g u)
    (w477261 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    X.w907786 E Φ u ≤ X.w907786 E Φ v := by
  classical
  obtain ⟨hAv, w980278, w494443, -⟩ := w814813 w683356 expansion w633919 sizes values w406510 X E Φ g v J hX hΦ w573381
  obtain ⟨-, w161208, w606706, -⟩ := w814813 w683356 expansion w633919 sizes values w406510 X E Φ g u J hX hΦ hu
  have hcard : card κ' = card κ := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) w477261
    simp only [finrank_span_eq_card hu.2.1, finrank_span_eq_card w573381.2.1] at h
    exact h
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard
  have hmem : ∀ a', ∃ c : κ → X.K, ∑ a, c a • v a = u a' := fun a' =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (w477261 ▸ Submodule.subset_span ⟨a', rfl⟩)
  choose C hC using hmem
  have w330812 : ∀ a' a, w854558 (G g) X.y (C a' a) := fun a' =>
    (w406510 X g κ v hX.1 w573381).2.2.1 (C a') fun i => by rw [hC a']; exact hu.2.2 a' i
  have hCA : ∀ a' a, C a' a ∈ X.z.A := fun a' a =>
    hX.2.2.2 _ (w968506 (w633919.le (i := 1) le_rfl (by norm_num)) (w330812 a' a))
  have w152692 := w835024 X.z (Matrix.of fun a' b' => C a' (e b')) fun a' b' => hCA a' (e b')
  set c : ℚ := X.z.val (Matrix.of fun a' b' => C a' (e b')).det with hc
  have hlocal : ∀ w, X.w497895 E Φ u w ≤ w440787 w c * X.w497895 E Φ v w ∧ c ≠ 0 := fun w => by
    obtain ⟨hlt, ⟨f, hf, -, hfv⟩, -⟩ := w161208 w
    have hfe : ∀ k, (f ∘ e.symm) k ∈ Φ ∧ X.w806907 E w ((f ∘ e.symm) k) := fun k => hf (e.symm k)
    have w107972 : X.z.val (w693344 u f) = c * X.z.val (w693344 v (f ∘ e.symm)) := by
      rw [w206029 u v e C hC f, v939105 X.z w152692 (hAv _ fun k => (hfe k).1)]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hfv, w107972, w489643 w683356]
      exact mul_le_mul_of_nonneg_left ((w980278 w).2.2 _ hfe) (w643846 w683356 w c)
    · rw [hfv, w107972, h0, zero_mul, w554335 w683356] at hlt
      exact lt_irrefl _ hlt
  have hc0 : c ≠ 0 := (hlocal none).2
  obtain ⟨w968205, w863149, -⟩ := w683356.2.2 c hc0
  have hle : (fun w => Real.log (X.w497895 E Φ u w)) ≤
      fun w => Real.log (w440787 w c) + Real.log (X.w497895 E Φ v w) := fun w => by
    dsimp only
    rw [← Real.log_mul (w349220 w683356 w hc0).ne' (w980278 w).1.ne']
    exact Real.log_le_log (w161208 w).1 (hlocal w).1
  calc X.w907786 E Φ u = ∑ᶠ w, Real.log (X.w497895 E Φ u w) := rfl
    _ ≤ ∑ᶠ w, (Real.log (w440787 w c) + Real.log (X.w497895 E Φ v w)) :=
        finsum_le_finsum w606706 ((w968205.union w494443).subset (Function.support_add _ _)) hle
    _ = ∑ᶠ w, Real.log (w440787 w c) + ∑ᶠ w, Real.log (X.w497895 E Φ v w) := finsum_add_distrib w968205 w494443
    _ = X.w907786 E Φ v := by rw [w863149, zero_add]; rfl

theorem w607449 : w433469 := by
  intro w683356 expansion G G' w633919 sizes values w406510 X E Φ g κ _ _ v J hX hΦ w573381
  obtain ⟨-, h1, h2, h3⟩ := w814813 w683356 expansion w633919 sizes values w406510 X E Φ g v J hX hΦ w573381
  refine ⟨h1, h2, h3, fun κ' _ _ v' hv' w477261 => le_antisymm ?_ ?_⟩
  · exact w204477 w683356 expansion w633919 sizes values w406510 X E Φ g v v' J hX hΦ w573381 hv' w477261
  · exact w204477 w683356 expansion w633919 sizes values w406510 X E Φ g v' v J hX hΦ hv' w573381 w477261.symm

end w439130.V.w214750.v131027
