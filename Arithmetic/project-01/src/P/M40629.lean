import P.M94257
import P.M43602
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.C.w816299
open MvPolynomial hiding funext
open Module w901613.w546555
open Matrix hiding map
open E291425 (w687479 w704041 w042895)
open w955610 (v818239)
noncomputable section

theorem w466653 {L ι : Type} [Field L] [NumberField L] [Fintype ι] (j : L →+* w687479) (x : ι → L) : v818239 (j ∘ x) = w901613.w168457 x :=
  w901613.X.w787510 j x
theorem w975590 {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → w687479} {y : κ → w687479}
    (a : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : v818239 y ≤ v818239 x := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := w901613.X.w597161 x y
  rw [w466653, w466653]
  exact w901613.w895634 fun b => (a b).imp (map_eq_zero j).1 fun ⟨c, u⟩ =>
    ⟨c, u.imp (fun v => j.injective v) fun v => j.injective (v.trans (map_neg j _).symm)⟩
theorem w453944 {L : Type} [Field L] {m : ℕ} {P : Fin 3 → w901613.v514832 L 1} (b : ∀ i, (P i).IsHomogeneous m) :
    w901613.T.w727134 (fun p : w901613.T.w529675 m => (P p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => p.2 i)) = P := funext fun i => by
  unfold w901613.T.w727134 w901613.w544947
  exact v891008 (σ := Fin (1 + 1)) (b i)
theorem ht : w384056 (k := w687479) @v818239 where
  sub := w975590
  mul := w901613.X.w697901
  lin := fun {ι κ _ _} A x => by
    obtain ⟨L, _, _, j, A, x, rfl, rfl⟩ := w901613.X.w597161 A x
    rw [show (fun l => ∑ i, (j ∘ A) (l, i) * (j ∘ x) i) = j ∘ fun l => ∑ i, A (l, i) * x i from funext fun l => by simp,
      w466653, w466653, w466653]
    cases isEmpty_or_nonempty κ
    · exact (w901613.w895634 fun _ => .inl (Fintype.sum_empty _)).trans
        (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (w901613.w779849 _)))
    · exact w901613.w572481 A x
  smul := fun x _ => w955610.w148100 x
  one := w955610.w980487 1
  mono := w901613.X.w320043
  small := fun {ρ κ _} R J w847787 a v v0 z => by
    obtain ⟨β, s, -, e, i⟩ := exists_linearIndependent' w687479 R
    have := i.finite_of_isNoetherian
    have := Fintype.ofFinite β
    obtain ⟨L, _, _, j, A, v, u, rfl⟩ := w901613.X.w597161 (fun p : β × κ => R (s p.1) p.2) v
    have r : ∀ b, R (s b) = j ∘ fun c => A (b, c) := fun b => funext fun c => congrFun u (b, c)
    have d : ∀ b w, R (s b) ⬝ᵥ j ∘ w = j ((fun c => A (b, c)) ⬝ᵥ w) := fun b w => by rw [r, j.map_dotProduct]
    obtain ⟨w, w579066, w247127, w187560⟩ := w901613.small (fun b c => A (b, c)) w847787 (fun b => (w466653 j _).ge.trans (r b ▸ a (s b))) LinearMap.id
      ⟨v, fun x => v0 (funext fun c => (map_eq_zero j).2 (congrFun x c)), fun b => (map_eq_zero j).1 ((d b v).symm.trans (z _))⟩
    refine ⟨j ∘ w, fun x => w579066 (funext fun c => (map_eq_zero j).1 (congrFun x c)), fun l => ?_, (w466653 j w).trans_le w187560⟩
    have : R l ∈ Submodule.span w687479 (Set.range (R ∘ s)) := e ▸ Submodule.subset_span ⟨l, rfl⟩
    generalize R l = y at this
    induction this using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact (d b w).trans ((map_eq_zero j).2 (w247127 b))
    | zero => exact zero_dotProduct _
    | add x y _ _ p q => rw [add_dotProduct, p, q, add_zero]
    | smul c x _ p => rw [smul_dotProduct, p, smul_zero]
  root := fun {q P e m} a b n t z => by
    have u := w453944 b
    refine (w901613.T.w299131 a _ (u.symm ▸ n) (u.symm ▸ z)).trans (add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (w975590 fun p => or_iff_not_imp_left.2 fun w => ?_) e.cast_nonneg) _) _)
    exact ⟨⟨p.1, _, mem_support_iff.2 w⟩, .inl rfl⟩
variable {ι : Type} [Fintype ι] {N e m D : ℕ} {S : ℝ}
omit [Fintype ι] in
theorem w385314 {P : ι → v288669 N} (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : P ≠ 0 := fun z => one_ne_zero (n 1 fun i => by simp [z])
theorem w749805 {P : ι → v288669 N} (g : ∀ i, (P i).IsHomogeneous e) (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : w211949 e P := fun G h c => by
  obtain ⟨r, q, w087246, w105579⟩ := E291425.v560693 P e g n
  have a : ∀ i j, X i ^ (r + e) * G j = (∑ l, q i l * G l) * P j := fun i j => by
    rw [← w105579, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (w385314 n)
  obtain ⟨t, u⟩ := (w901613.v838904.w857491 w687479 N (r + e)).v870094 (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (w087246 i l).mul (h l)) fun i l => mul_right_cancel₀ hj (by
      rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (r + e) (X_ne_zero 0)) (by rw [a, u, ← mul_assoc, mul_comm _ (C t)]; rfl)⟩
theorem w411621 {P : ι → v288669 1} (c : Fintype.card ι ≤ 3) (m0 : 0 < m) (d : m ≤ D) (g : ∀ i, (P i).IsHomogeneous m)
    (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) {Y : Set (w480226 1)} (w902116 : w901613.v893965 (2 * D) Y) (s : 1 ≤ S)
    (b : ∀ x ∈ Y, v818239 x + v818239 (fun i => eval x (P i)) ≤ S) :
    w573381 @v818239 P ≤ (156 * D ^ 4 : ℕ) * S ∧ ∀ t, w854751 P t → v818239 t ≤ (352 * D ^ 4 : ℕ) * S := by
  have d1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (m0.trans_le d)
  have d2 : (m : ℝ) ≤ D := Nat.cast_le.2 d
  have a := ht.w606759 g (w385314 n) (w749805 g n) (fun G u => w901613.w023851.1 w902116 G _ u (by omega)) (J := D * S) (by positivity) (fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b x y) D.cast_nonneg)
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right d2 (w955610.w663510 _)) (le_mul_of_one_le_left (w955610.w663510 _) d1))
    (c := 12 * D ^ 2) (by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul c (Nat.pow_le_pow_left (show m + 1 ≤ 2 * D by omega) _)).trans_eq (by ring))
  have r := w773159 (a := 12) (j := 1) d1 s
  push_cast at a r ⊢
  refine ⟨by linarith, fun t u => ?_⟩
  have := ht.w013419 m0 g (w749805 g n) (not_forall.1 fun z => one_ne_zero (congrFun (n _ z) 0)) u
  have : (m : ℝ) ^ 2 ≤ D ^ 4 * S := ((pow_le_pow_left₀ m.cast_nonneg d2 2).trans (pow_le_pow_right₀ d1 (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) s)
  linarith
theorem w967577 (φ : ℕ → w463224 1) (k : ℕ) {t} (u : w854751 (comp φ k).F t) : ∃ i < k, w854751 (φ i).F ((comp φ i).v987712 t) := by
  induction k with
  | zero => exact (w703466 u).elim
  | succ k ih => exact (w854751.comp u).elim (fun v => let ⟨i, a, b⟩ := ih v; ⟨i, by omega, b⟩) fun v => ⟨k, by omega, v⟩

structure w342987 (f : w463224 2) (J : ℕ) extends w151962 f (3 * J) where
  (D C₀ : ℕ)
  (U τ : ℝ)
  X : ℕ → Set (w480226 1)
  two : 2 ≤ f.d
  one : 1 ≤ τ ∧ 1 ≤ U
  le : ∀ j ≤ 3 * J, m j ≤ D
  gen : ∀ j ≤ 3 * J, w901613.v893965 (2 * (f.d ^ 2 * D ^ 2)) (X j)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, v818239 t ≤ τ ∧ v818239 (v749107 (ι j) t) ≤ U
  w373349 : ∀ j < 3 * J, ∀ t ∈ X j, v818239 ((φ j).v987712 t) ≤ τ
  ge : ∀ j < 3 * J, ∀ z, (φ j).d * v818239 z ≤ v818239 ((φ j).v987712 z) + C₀ * (τ + 1)
namespace w342987
variable {f : w463224 2} {J j k : ℕ} (c : w342987 f J) {t : w480226 1}
def W : ℝ := c.τ + c.U / f.d ^ J
def Φ (j k : ℕ) : w463224 1 := comp (fun i => c.φ (j + i)) k
def θ (u : ℕ) : ℝ := ((2 * c.C₀ + (u + 704 * f.d ^ 8)) * c.D ^ 7 : ℕ) * c.W
theorem v634011 : 1 ≤ c.D := (c.pr 0).v585129.trans_le (c.le 0 (Nat.zero_le _))
theorem w352017 : c.τ ≤ c.W := le_add_of_nonneg_right (div_nonneg (zero_le_one.trans c.one.2) (by positivity))
theorem v532899 : 1 ≤ c.τ + c.U := by linarith [c.one.1, c.one.2]
theorem w164613 : c.τ + c.U ≤ f.d ^ J * c.W := w080042 (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)) (zero_le_one.trans c.one.1)
theorem v037707 (a : j + k ≤ 3 * J) {B n u : ℕ} (b : v818239 ((c.Φ j k).v987712 t) ≤ B * (f.d ^ k * c.W)) (n1 : 1 ≤ n)
    (e : B ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : v818239 t ≤ n * c.θ u := by
  have w565506 := c.one.1
  have : ∀ k, j + k ≤ 3 * J → (f.d : ℝ) ^ k * (c.m j * v818239 t - c.D * (c.C₀ * (c.τ + 1))) ≤
      c.m (j + k) * v818239 ((c.Φ j k).v987712 t) - c.D * (c.C₀ * (c.τ + 1)) := fun k => by
    induction k with
    | zero => exact fun _ => by rw [pow_zero, one_mul, show (c.Φ j 0).v987712 t = t from funext fun i => aeval_X _ _]; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, show (c.Φ j (k + 1)).v987712 t = (c.φ (j + k)).v987712 ((c.Φ j k).v987712 t) from E291425.v838904.w755973 _ _ _]
      exact v385814 (ih (by omega)) (by exact_mod_cast (c.step (j + k) a).1) (c.ge _ a _) (Nat.cast_nonneg _)
        (Nat.cast_le.2 (c.le _ a)) (by exact_mod_cast c.two) (by positivity)
  refine (v073874 (this k a) (pow_pos (Nat.cast_pos.2 f.d_pos) _) (Nat.one_le_cast.2 (c.pr j).v585129) (Nat.cast_le.2 (c.le _ a))
    (Nat.cast_nonneg _) (w955610.w663510 _) (w955610.w663510 _) (Nat.cast_nonneg _) b w565506 c.w352017).trans ?_
  rw [θ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast w816299.v551004 c.v634011 n1 e) (zero_le_one.trans (w565506.trans c.w352017))
theorem v291249 (a : j ≤ 3 * J) : w573381 @v818239 (c.ι j) ≤ (156 * c.D ^ 4 : ℕ) * (c.τ + c.U) ∧
    ∀ t, w854751 (c.ι j) t → v818239 t ≤ (352 * c.D ^ 4 : ℕ) * (c.τ + c.U) :=
  w411621 (Fintype.card_fin 3).le (c.pr j).v585129 (c.le j a) (c.pr j).hom.1 (c.pr j).nz ((c.gen j a).mono (Nat.mul_le_mul_left _
    ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)))) subset_rfl) c.v532899
    fun x y => add_le_add (c.low j a x y).1 (c.low j a x y).2
theorem pull (a : j + k ≤ 3 * J) {V : v288669 2} (v : V.IsHomogeneous e) : ∃ x : w687479, x ≠ 0 ∧
    (c.Φ j k).pull (bind₁ (c.ι (j + k)) V) = C x * bind₁ (c.ι j) ((f.pow k).pull V) :=
  let ⟨x, x0, w⟩ := (v387518 f _ c.tow151962 j k a).2
  ⟨x ^ e, pow_ne_zero _ x0, (bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · V) (funext w)).trans (E291425.w399216 v (C x) _)).trans
    (congrArg₂ _ (map_pow C x e).symm (bind₁_bind₁ _ _ _).symm))⟩
theorem w095070 (a : j ≤ 2 * J) {V : v288669 2} (v : V.IsHomogeneous e) (w568829 : e ≤ k) {H n u : ℕ} (h : v926915 V ≤ H * (c.τ + c.U))
    (q : ¬ c.q (j + J) ∣ V) (z : eval (v749107 (c.ι j) t) ((f.pow J).pull V) = 0) (n1 : 1 ≤ n)
    (l : (k + 2) ^ 3 * c.D ^ 2 + (H + k * (156 * c.D ^ 4)) ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : v818239 t ≤ n * c.θ u := by
  have b : j + J ≤ 3 * J := by omega
  obtain ⟨x, -, w⟩ := c.pull b v
  refine c.v037707 b ((ht.root v (c.pr _).hom.1 (mt (v456779 (c.pr _) v).1 q) _ (((c.Φ j J).w506261 t _).symm.trans (by
    rw [w, map_mul]; exact mul_eq_zero_of_right _ ((w795709 _ _ _).symm.trans z)))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left c.w164613 (Nat.cast_nonneg _)))) n1 l
  conv_rhs => rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul k, add_mul, add_mul, mul_assoc]
  exact add_le_add ((Nat.cast_le.2 (v989661 c.v634011 (c.le _ b) w568829)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) c.v532899))
    (add_le_add h (mul_le_mul (Nat.cast_le.2 w568829) (c.v291249 b).1 (w955610.w663510 _) (Nat.cast_nonneg _)))
theorem v379739 (a : j ≤ 2 * J) {V : v288669 2} (v : w036667 k V) {u : ℕ} (h : v926915 V ≤ k * (u * c.U)) (q : ¬ c.q (j + J) ∣ V)
    (z : eval (v749107 (c.ι j) t) ((f.pow J).pull V) = 0) : v818239 t ≤ (k + 2) ^ 3 * c.θ u := by
  exact_mod_cast c.w095070 a v.1.2 v.2 (H := k * u) (h.trans (by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one.trans c.one.1)) (Nat.cast_nonneg _))) q z
    (Nat.pow_pos (Nat.succ_pos _)) (w570428 c.v634011 (Nat.pow_pos f.d_pos))
theorem v405800 {i : ℕ} (a : i ≤ 2 * J) (b : j ≤ 2 * J) (n : i ≠ j) (u : ℕ) (z : eval (v749107 (c.ι j) t) (c.q i) = 0) : v818239 t ≤ c.θ u := by
  have l : i + J ≤ 3 * J := by omega
  have p := c.pr (i + J)
  have d := c.le _ l
  have d1 := c.v634011
  have s := c.v532899
  obtain ⟨G, w400965, w979360, G2, w792351⟩ := ht.w474205 (P := fun _ : Unit => c.q (i + J)) (fun _ => p.hom.2)
    (fun x => p.prime.ne_zero (congrFun x ())) (fun (_ : c.X (i + J)) _ => 1) (fun x => v749107 (c.ι (i + J)) x.1)
    (J := c.D * (c.τ + c.U)) (by positivity) (fun x => by
      rw [w955610.w980487, zero_add]
      exact mul_le_mul (Nat.cast_le.2 d) ((c.low _ l _ x.2).2.trans (le_add_of_nonneg_left (zero_le_one.trans c.one.1)))
        (w955610.w663510 _) (Nat.cast_nonneg _)) (fun x => by simp [w795709, p.on]) (c := 8 * c.D ^ 3) (by
      rw [Fintype.card_fin, Fintype.card_unit, one_mul]
      exact (Nat.pow_le_pow_left (show c.m (i + J) + 1 ≤ 2 * c.D by omega) _).trans_eq (by ring))
  have g : bind₁ (c.ι (i + J)) (G ()) = 0 := w901613.w023851.1 (c.gen _ l) _ _ ((w979360 ()).aeval _ p.hom.1)
    (((Nat.mul_le_mul d d).trans_eq (sq _).symm).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)).trans
      (Nat.le_mul_of_pos_left _ two_pos))) fun x y => by simpa [w795709] using G2 ⟨x, y⟩
  obtain ⟨x, x0, w⟩ := c.pull l (w979360 ())
  rw [g, map_zero, eq_comm, mul_eq_zero_iff_left (C_ne_zero.2 x0), v456779 (c.pr i) ((f.pow J).w295335 (w979360 ()))] at w
  have r := w773159 (a := 8) (j := 2) (Nat.one_le_cast.2 d1) s
  simpa using c.w095070 b (w979360 ()) d (H := 72 * c.D ^ 6) ((ht.w964900 (P := G) (y := fun α : (G ()).support => (G ()).coeff α) fun α => .inr ⟨(), α.1, .inl rfl⟩).trans (by
    push_cast at w792351 r ⊢; linarith)) (fun v => by
      have := (c.v812981 (S := {i + J, j + J}) (fun y => w400965 (funext fun _ => y)) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨l, (v456779 p (w979360 ())).1 g⟩, by omega, v⟩)).trans (w979360 ()).totalDegree_le
      rw [Finset.sum_pair (by omega)] at this
      have := (c.pr (j + J)).v585129
      omega) (zero_dvd_iff.1 (z ▸ map_dvd (eval _) w)) le_rfl (w074350 (u := u) d1 (Nat.pow_pos f.d_pos))
theorem w823203 (a : j ≤ 2 * J) (b : k ≤ J) (u : ℕ) (z : w498032 (fun i => bind₁ (c.ι j) ((f.pow k).F i)) t) : v818239 t ≤ c.θ u := by
  have l : j + J ≤ 3 * J := by omega
  have d1 := c.v634011
  have d2 : 0 < f.d ^ 8 := Nat.pow_pos f.d_pos
  have w565506 := c.one.1
  obtain ⟨x, -, w⟩ := (v387518 f _ c.tow151962 j J l).2
  have y := (w854751.post z (f.pow (J - k)).F).smul x
  rw [show (fun i => C x * bind₁ (fun i => bind₁ (c.ι j) ((f.pow k).F i)) ((f.pow (J - k)).F i)) =
    fun i => bind₁ (c.Φ j J).F (c.ι (j + J) i) from funext fun i => ((w i).trans (by
      rw [show f.pow J = _ from (congrArg _ (Nat.add_sub_cancel' b).symm).trans (f.v655958 k (J - k))]
      exact congrArg _ (bind₁_bind₁ _ _ _))).symm] at y
  refine le_of_le_of_eq ?_ (show (1 : ℕ) * c.θ u = _ by rw [Nat.cast_one, one_mul])
  rcases y.comp with y | y
  · obtain ⟨i, w674330, y⟩ := w967577 _ _ y
    have s : j + i < 3 * J := by omega
    refine c.v037707 s.le (((w411621 (by simp) (c.φ _).d_pos (c.step _ s).2.1 (c.φ _).hom (c.φ _).w721993 ((c.gen _ s.le).mono
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))) subset_rfl) (by linarith)
      fun x y => add_le_add (c.low _ s.le x y).1 (c.w373349 _ s x y)).2 _ y).trans ?_) le_rfl (B := 704 * f.d ^ 8)
      (((Nat.le_add_left _ u).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))).trans_eq (one_mul _).symm)
    refine le_of_eq_of_le (by push_cast; ring) (mul_le_mul_of_nonneg_left (c.w352017.trans (le_mul_of_one_le_left
      (zero_le_one.trans (w565506.trans c.w352017)) (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)))) (Nat.cast_nonneg _))
  · exact c.v037707 l (((c.v291249 l).2 _ y).trans (mul_le_mul_of_nonneg_left c.w164613 (Nat.cast_nonneg _))) le_rfl
      ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right d1 (by norm_num))).trans_eq (one_mul _).symm)
end w342987

end
end w456828.C.w816299
