import P.M79667

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w449706
open Matrix w581521.L w581521.w926680 w581521.w926680.A w581521.w926680.U w581521.w569026.w708367 Submodule
open w240050.w620167 (w823596 w347119 v959090 w287158)
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 w056596)
open N.A (w553413 w111766 w857025)
open N.w931005 (w374330 v401834 w128473)
open NormedSpace (exp)
open scoped N.w931005
section
variable {n W : ℕ} {D H : w063846} {l : w427199 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : w295602 D.n ℝ} {q : ℚ}
  {y : w295602 H.n ℝ} {γ : w473129 D.n} {γ' : w473129 H.n}
abbrev w622489 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin a) (Fin b) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem w865032 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) : w622489 (A * B) = w622489 A * w622489 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w342742 {a b : ℕ} : Function.Injective (w622489 : Matrix (Fin a) (Fin b) ℤ → _) := map_injective Int.cast_injective
theorem w309456 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : w921278 1 A) : ∃ B, w622489 B = A := let ⟨q, _, l, k⟩ := h
  ⟨of fun i j => (A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 ((by omega : q = 1) ▸ k i j))⟩
theorem w545402 {n M : ℕ} {A : w427199 n ℤ} : w217210 M A 1 ↔ ∃ B, w622489 A = 1 + (M : ℚ) • w622489 B := ⟨fun h => by
    choose B e using h
    exact ⟨of B, Matrix.ext fun i j => by simp [sub_eq_iff_eq_add'.1 (e i j), one_apply]⟩,
  fun ⟨B, e⟩ i j => ⟨B i j, Int.cast_injective (α := ℚ) (by simpa [one_apply, sub_eq_iff_eq_add'] using congrFun₂ e i j)⟩⟩
theorem w721927 {g g' s : w427199 D.n ℚ} {M : ℕ} (i : D.Hom D g) (e : g * g' = 1) (d' : w921278 1 g') (d : w921278 1 s) (k : g = 1 + (M : ℚ) • s) :
    ∃ γ ∈ D.w499190 M, w277309 γ = g := by
  obtain ⟨⟨B, rfl⟩, S, rfl⟩ := w309456 d', w309456 d
  obtain ⟨A, rfl⟩ : ∃ A, w622489 A = g := ⟨1 + of fun i j => M * S i j, k ▸ Matrix.ext fun i j => by simp [one_apply]⟩
  have j : D.v463352 D (w622489 A) := ⟨v791575.2 (.of_mul_eq_one _ e), rfl, i⟩
  replace e : A * B = 1 := w342742 ((w865032 _ _).trans (e.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have z : ∀ x, w622489 (ad D.L ℤ x) = ad D.L ℚ (w684624 x) := fun x => Matrix.ext fun i j => by simp [ad, w684624, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, ((w229411 D M).1 _).2 ⟨⟨fun x => w342742 ?_, ?_⟩, w545402.2 ⟨S, k⟩⟩, rfl⟩
  · rw [w865032, w865032, z, z, i.1]; exact congrArg (ad D.L ℚ · * _) (funext fun i => by simp [w684624, mulVec, dotProduct])
  exact (congrArg (·.mulVec '' D.X) (Top.w782741.w891840 A)).symm.trans ((Set.image_subset_iff.2 i.2).antisymm (w984431 j).2)
theorem w287438 {M : ℕ} (m : γ ∈ D.w499190 M) : D.v463352 D (w277309 γ) ∧ ∃ B, w277309 γ = 1 + (M : ℚ) • w622489 B :=
  let a := ((w229411 D M).1 γ).1 m; ⟨(w229411 D M).2 γ a.1, w545402.1 a.2⟩
theorem w745033 (γ : w473129 n) : w277309 γ * w277309 γ⁻¹ = 1 ∧ w277309 γ⁻¹ * w277309 γ = 1 := w619373 γ
theorem w062832 {A : Matrix (Fin D.n) (Fin H.n) ℚ} (e : w277309 γ * A = A * w277309 γ') : w277309 γ⁻¹ * A = A * w277309 γ'⁻¹ := by
  rw [← Matrix.mul_one (_ * A), ← (w745033 γ').1, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, ← e, ← Matrix.mul_assoc, (w745033 γ).2,
    Matrix.one_mul]
theorem w304916 {A : Matrix (Fin D.n) (Fin H.n) ℚ} {δ δ'} (e : w277309 γ * A = A * w277309 γ') (f : w277309 δ * A = A * w277309 δ') :
    w277309 (γ * δ) * A = A * w277309 (γ' * δ') := by
  rw [show w277309 (γ * δ) = w277309 γ * w277309 δ from w283727 _ _, show w277309 (γ' * δ') = w277309 γ' * w277309 δ' from w283727 _ _, Matrix.mul_assoc, f,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem w365676 {a b : ℕ} {A : w427199 a ℚ} {B : w427199 b ℚ} {C : Matrix (Fin a) (Fin b) ℚ} (e : A * C = C * B) (u) :
    w343542 A *ᵥ w343542 C *ᵥ u = w343542 C *ᵥ w343542 B *ᵥ u := by rw [mulVec_mulVec, mulVec_mulVec, ← w932100, ← w932100, e]
theorem w411693 (γ : w473129 n) (u) : v089970 γ u = w343542 (w277309 γ) *ᵥ u := congrArg (· *ᵥ u) (w280287 γ).symm
variable (D l) in
def w065886 : Submodule ℝ (w295602 D.n ℝ) where
  carrier := {z | w343542 l *ᵥ z = z ∧ ∀ a, w343542 l *ᵥ a = a → ⁅a, z⁆ = 0}
  add_mem' u v := ⟨by rw [mulVec_add, u.1, v.1], fun a e => by rw [lie_add, u.2 a e, v.2 a e, add_zero]⟩
  zero_mem' := ⟨mulVec_zero _, fun a _ => lie_zero a⟩
  smul_mem' _ _ u := ⟨by rw [mulVec_smul, u.1], fun a e => by rw [lie_smul, u.2 a e, smul_zero]⟩
theorem w410811 (m : γ ∈ D.w499190 3) (e : w277309 γ * l = l * w277309 γ) {x} (h : x ∈ w409063 D (w093127 l)) {z} (a : z ∈ w061356 D.n) (b : z ∈ w065886 D l) :
    w343542 (w277309 γ) *ᵥ z = z := by
  obtain ⟨i, B, k⟩ := w287438 m
  have r := (w873925 i).1
  have C := w130284 h.1
  have g : ∀ z ∈ w065886 D l, w343542 (w277309 γ) *ᵥ z ∈ w065886 D l := fun z b => ⟨by rw [← w365676 e, b.1], fun a f => by
    rw [← one_mulVec a, ← w261683, ← (w745033 γ).1, w932100, ← mulVec_mulVec]
    exact (w638486 r _ _).symm.trans (by rw [b.2 _ (by rw [← w365676 (w062832 e), f]), mulVec_zero])⟩
  have q : ∀ u, ∀ z ∈ w065886 D l, 𝐐[D, x] (w343542 (w277309 γ) *ᵥ u) (w343542 (w277309 γ) *ᵥ z) = 𝐐[D, x] u z := fun u z b => by
    rw [w139089 ((g z b).2 x h.2), w139089 (b.2 x h.2)]; exact congrArg _ (w699579 r u z)
  induction o : ⌊𝐐[D, x] z z⌋₊ using Nat.strong_induction_on generalizing z with | _ o ih =>
  obtain ⟨w, w247127, w187560⟩ : ∃ w ∈ w061356 D.n, w343542 (w277309 γ) *ᵥ z - z = (3 : ℝ) • w := ⟨_, w243855 B a, by
    rw [k, w283705, w261683, w088065, Top.w782741.w891840, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec]; simp⟩
  have w850106 : w ∈ w065886 D l := (smul_mem_iff _ three_ne_zero).1 (w187560 ▸ sub_mem (g z b) b)
  by_contra d
  have p := C.v308542 (x := z) fun o => d (by rw [o, mulVec_zero])
  have s := C.w011492 (w343542 (w277309 γ) *ᵥ z) z
  obtain ⟨j, t⟩ := w851700 a a
  rw [w187560, w857025, q z z b] at s
  have := q z w w850106
  rw [ih _ (o ▸ (Nat.floor_lt (C.w374192 w)).2 (by
    rw [natCast_floor_eq_intCast_floor p.le, w139089 (b.2 x h.2), t, ← Int.cast_neg, Int.floor_intCast, Int.cast_neg, ← t,
      ← w139089 (b.2 x h.2)]; linarith)) w247127 w850106 rfl, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, w187560] at this
  exact d (sub_eq_zero.1 (by rw [w187560, C.w562895 (x := w) (by simpa using this), smul_zero]))
def w381933 (D : w063846) (l : w427199 D.n ℚ) (W : ℕ) : Set (w295602 D.n ℝ) := {z | z ∈ w061356 D.n ∧ z ∈ w065886 D l ∧ -w374330 D z z ≤ W}
theorem w768379 {W' : ℕ} (w : W ≤ W') : span ℝ (w381933 D l W) ≤ span ℝ (w381933 D l W') :=
  span_mono fun _ a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 w)⟩
variable (n W D H l φ ψ c q) in
structure w670450 : Prop where
  L : w915273 D H l φ ψ c q
  o : v364617 n W D
  o' : v364617 n W H
  d1 : w921278 1 φ
  sat : ∀ B : w427199 H.n ℚ, w921278 1 (φ * B) → w921278 1 B
  dp : w921278 W ψ
  dl : w921278 W l
  w247127 : q ≤ W
  w187560 : 1 ≤ W * q
  z : c ∈ span ℝ (w381933 D l W)
namespace w670450
variable (I : w670450 n W D H l φ ψ c q)
include I
theorem mono {W' : ℕ} (w : W ≤ W') : w670450 n W' D H l φ ψ c q := ⟨I.L, I.o.mono w, I.o'.mono w, I.d1, I.sat, w278755 I.dp w, w278755 I.dl w,
  I.w247127.trans (Nat.cast_le.2 w), I.w187560.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w) I.L.q0.le), w768379 w I.z⟩
theorem w828527 (m : γ ∈ D.w499190 3) (e : w277309 γ * l = l * w277309 γ) : w343542 (w277309 γ) *ᵥ c = c :=
  (span_le (p := LinearMap.eqLocus (w343542 (w277309 γ)).mulVecLin .id)).2 (fun _ a => w410811 m e (I.L.v509008 w347119) a.1 a.2.1) I.z
theorem v163401 (m : γ ∈ D.w499190 3) (e : w277309 γ * l = l * w277309 γ) : ∃ γ' ∈ H.w499190 3, w277309 γ * φ = φ * w277309 γ' := by
  have Y := I.L
  have j := v857391.1 Y.S.hom.2.1
  have fx : ∀ γ ∈ D.w499190 3, w277309 γ * l = l * w277309 γ → ∀ x ∈ w409063 D (w093127 l), w343542 (w277309 γ) *ᵥ x ∈ w409063 D (w093127 l) := fun γ m e x a =>
    ⟨(w287438 m).1.2.2.2 x a.1, (w365676 e x).symm.trans (congrArg _ a.2)⟩
  have k : ∀ γ ∈ D.w499190 3, w277309 γ * l = l * w277309 γ → w277309 γ * φ = φ * (ψ * w277309 γ * φ) := fun γ m e => w246276 fun u => by
    obtain ⟨b, f⟩ := Y.all (A := w277309 γ) (fun x a x' a' => Y.v157470 (fx γ m e x a) (fx γ m e x' a')) u
    simp only [← mulVec_mulVec, ← f, mulVecLin_apply]
    rw [mulVec_mulVec b ψ, Y.v414535, one_mulVec]
  have w456038 := k γ m e
  have w475049 := k _ (inv_mem m) (w062832 e)
  obtain ⟨i, B, b⟩ := w287438 m
  have s : ψ * w277309 γ * φ = 1 + ((3 : ℕ) : ℚ) • (ψ * w622489 B * φ) := by
    rw [b, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Y.v414535, Matrix.mul_smul, Matrix.smul_mul]
  refine (w721927 (g := ψ * w277309 γ * φ) ⟨fun x => v745273 j ?_, fun y a => ?_⟩ (v745273 j (by
    rw [← Matrix.mul_assoc, ← w456038, Matrix.mul_assoc, ← w475049, ← Matrix.mul_assoc, (w745033 γ).1, Matrix.one_mul, Matrix.mul_one]))
    (I.sat _ (w475049 ▸ v481606 (w328507 _) I.d1)) (I.sat _ ?_) s).imp fun _ => And.imp_right fun a => w456038.trans (congrArg _ a.symm)
  · rw [← Matrix.mul_assoc, ← w456038, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, i.2.2.1, Matrix.mul_assoc, w456038,
      ← Matrix.mul_assoc φ (ad _ _ _), (Y.S.hom.2.2 _).1, mulVec_mulVec, mulVec_mulVec, ← w456038, Matrix.mul_assoc _ φ, ← w456038]
  · obtain ⟨y', p, f⟩ := Y.w020667 (fx γ m e _ (Y.v509008 a)).1 (fx γ m e _ (Y.v509008 a)).2
    rw [mulVec_add, I.w828527 m e, add_left_inj, w365676 w456038] at f
    exact ((Y.v385814 _).symm.trans ((congrArg _ f).trans (Y.v385814 _)) ▸ p :)
  rw [s, b, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_right_inj, Matrix.smul_mul, Matrix.mul_smul] at w456038
  exact smul_right_injective _ (by norm_num) w456038 ▸ v481606 (w328507 B) I.d1
theorem w293049 (m : y ∈ H.X) {k : ℕ} {S} (s : S ⊆ w812906 H y (W ^ k)) (h : y ∈ span ℝ S) : ∃ S' ⊆ w812906 D (w343542 φ *ᵥ y + c) (W ^ (k + 1) : ℕ),
    w343542 φ *ᵥ y + c ∈ span ℝ S' ∧ ((∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → ∀ a ∈ S', ∀ b ∈ S', ⁅a, b⁆ = 0) := by
  rw [Nat.cast_pow]
  refine ⟨(w343542 φ).mulVecLin '' S ∪ w381933 D l W, Set.union_subset (Set.image_subset_iff.2 fun u a => pow_succ' (W : ℝ) k ▸ I.L.up I.d1 I.w247127 (s a) m)
    fun z a => ⟨a.1, (w139089 (a.2.1.2 _ (I.L.v509008 m).2)).trans_le (a.2.2.trans ((w389279 I.o.v224196 k).trans_eq (pow_one _)))⟩,
    add_mem (span_mono Set.subset_union_left (apply_mem_span_image_of_mem_span _ h)) (span_mono Set.subset_union_right I.z), fun k => ?_⟩
  rintro _ (⟨a, p, rfl⟩ | p) _ (⟨b, r, rfl⟩ | r)
  exacts [(I.L.v451631 a b).symm.trans (by rw [k a p b r, mulVec_zero]), r.2.1.2 _ (I.L.v073874 a), v940888 (p.2.1.2 _ (I.L.v073874 b)), r.2.1.2 _ p.2.1.1]
end w670450
theorem w573453 (w : w264673) (z : w047011) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q, w670450 n W D H l φ ψ c q → ∀ y ∈ H.X,
    (w467740 H W y → w467740 D (W ^ k) (w343542 φ *ᵥ y + c)) ∧ (w467740 D W (w343542 φ *ᵥ y + c) → w467740 H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := w500071 w z n
  obtain ⟨c2, b⟩ := w830975 w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, w624511⟩ := a H W y (w277309 1) I.o' s (w287438 (M := 3) (one_mem _)).1 (w278755 (w328507 _) (one_le_two.trans I.o.2.2.2))
      ((w411693 1 y).symm.trans ((congrArg (· *ᵥ y) w533388).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, w823203⟩ := I.w293049 (k := c1 + 2) m (s1.trans (w086630 (w487574 I.o.v224196 (by omega)))) w624511
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.v509008 m).1 t1 (w823203 fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, w624511⟩ := a D W _ l I.o s I.L.i I.dl (I.L.v509008 m).2
  obtain ⟨k, w450000, e⟩ := I.L.w807418 I.dp I.w187560 m
  refine b H _ y ((k • (w343542 ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ w450000).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • w343542 ψ *ᵥ u, k • w343542 ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.w182488 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.v385814, I.L.w544219, add_zero] using
    apply_mem_span_image_of_mem_span (k • (w343542 ψ).mulVecLin) w624511
end
variable {D H : w063846} {n W : ℕ} {T r : ℝ}
theorem w237190 (l : D.n ≤ n) (t : 2 ≤ T) {p a b} (m : a ∈ D.X) (m' : b ∈ D.X) (u : w056596 D r p a) (v : w056596 D r p b) (z : r ^ 2 ≤ 1) :
    𝐐[D, b] (a - b) (a - b) ≤ T ^ (n * 3 + 7) * r ^ 2 := by
  have k := w968726 l t
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have f : ∀ a ∈ D.X, w056596 D r p a → ∀ v, 𝐐[D, p] v v ≤ 5 * T ^ n * 𝐐[D, a] v v := fun a m u v => (v387518 (w130284 m) p v).trans
    (mul_le_mul_of_nonneg_right (by
      have := (w130284 m).w639026 (p - a) a
      rw [sub_add_cancel, w128473 a (p - a)] at this
      linarith [u.2, w544884 (w915505 m)]) ((w130284 m).w374192 v))
  have g1 := (f b m' v b).trans (mul_le_mul_of_nonneg_left ((w544884 (w915505 m')).trans (w548571 l t)) (by positivity))
  have g2 := (f a m u (p - a)).trans (mul_le_mul_of_nonneg_left ((w128473 _ _ _).trans_le u.2) (by positivity))
  have w731638 := (v387518 (w130284 u.1) b (p - a)).trans (mul_le_mul (by nlinarith : _ ≤ 11 * (T ^ n * T ^ n)) g2 ((w130284 u.1).w374192 _) (by positivity))
  have w969539 := (w130284 m').w011492 (p - b) (p - a)
  have w120277 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) (by linarith : 1 ≤ T ^ n)) (sq_nonneg r)
  have w393090 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two t 7) (by positivity : 0 ≤ (T ^ n) ^ 3 * r ^ 2)
  rw [sub_sub_sub_cancel_left, w128473 b (p - b)] at w969539
  rw [pow_add, pow_mul]
  linarith [v.2, sq_nonneg r]
theorem w988202 (t : 2 ≤ W) {a b c i : ℕ} (p : a ≤ W ^ (i + 1)) (q : b ≤ W ^ (i + 1)) (u : c ≤ W ^ (i + 1)) (k : ℕ) :
    (a + b + c + 2) ^ k ≤ W ^ ((i + 3) * k) := by
  have : 2 ≤ W ^ (i + 1) := t.trans (Nat.le_self_pow i.succ_ne_zero W)
  have := Nat.mul_le_mul_left (W ^ (i + 1)) (Nat.mul_le_mul t t)
  exact pow_mul W _ k ▸ Nat.pow_le_pow_left (by rw [pow_succ, pow_succ, mul_assoc]; omega) k
theorem w596892 (t : 2 ≤ W) {a b : ℕ} (p : a ≤ W) (q : b ≤ W) (k : ℕ) : (a + b + 2) ^ k ≤ W ^ (3 * k) :=
  w988202 (i := 0) (c := 0) t (p.trans_eq (pow_one W).symm) (q.trans_eq (pow_one W).symm) (Nat.zero_le _) k
theorem w230358 (h : w335350) (n : ℕ) : ∃ k, ∀ W D l y, v364617 n W D → D.v463352 D l → w921278 W l → y ∈ w409063 D (w093127 l) →
    ∃ x ∈ w409063 D (w093127 l), w739545 D (W ^ (k + 1)) x := let ⟨c, h⟩ := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, w526998 a.2.1
    ((w596892 o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem w308254 (h : w335350) (n : ℕ) : ∃ k, ∀ W D, v364617 n W D → ∃ x, w739545 D (W ^ (k + 1)) x := (w230358 h n).imp fun _ h W D o =>
  (h W D (w277309 1) _ o (w287438 (M := 3) (one_mem _)).1 (w278755 (w328507 _) (one_le_two.trans o.2.2.2))
    ⟨w347119, by rw [w280287, w533388, one_mulVec]⟩).imp fun _ a => a.2
theorem v498322 (w : w264673) (h : w335350) (z : w008321) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q Γ, w670450 n W D H l φ ψ c q → w816164 D Γ W →
    ∃ Γ', w816164 H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, w277309 γ * φ = φ * w277309 γ' ∧ w277309 γ * l = l * w277309 γ := by
  obtain ⟨c0, s⟩ := w582664 w n
  obtain ⟨c1, h⟩ := w308254 h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨w915672, w⟩ := w n
  obtain ⟨b, w747348, w583709⟩ : ∃ b, (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * w915672 + (1 + (n * 3 + 7)) ≤ b := ⟨_, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, w456816⟩ := h W H I.o'
  have w247127 := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono w247127
  replace v : w816164 D Γ _ := ⟨v.1, v.2.1, v.2.2.trans w247127⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v w456816
  have t := I.o.v224196
  replace w247127 := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (w473129 H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, w277309 γ * φ = φ * w277309 γ' ∧ w277309 γ * l = l * w277309 γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', w304916 e e', w304916 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [w277309], by simp [w277309]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, w062832 e, w062832 f⟩ }
  have t1 : ∀ δ : H.w499190 3, w739545 H W (w343542 (w277309 δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! w561233 (N := 1) (w287438 (inv_mem δ.2)).1 (inv_eq_right_inv (w745033 δ.1).2 ▸ w328507 _) w456816
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 w731638 _ w969539 using fun δ : H.w499190 3 => s2 l _ I.L.i (w278755 I.dl w247127) (I.L.v509008 (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, w780697, -⟩ := I.w293049 (t1 δ).1 subset_rfl (w620905 B trivial)
    exact w717044 I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).v224196 (I.L.v509008 (t1 δ).1).1 (span_mono u1 w780697) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (w487574 t w747348)))
  have j : Function.Injective fun a : H.w499190 3 ⧸ Γ'.subgroupOf (H.w499190 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : w277309 ((γ δ')⁻¹ * γ δ) = w277309 (γ δ')⁻¹ * w277309 (γ δ) := w283727 _ _
    have e1 : w277309 ((γ δ')⁻¹ * γ δ) * l = l * w277309 ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← w731638, e, ← mul_one (p δ').1, ← (w745033 (γ δ')).1, ← mul_assoc (p δ').1, w731638, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (w745033 _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.v163401 (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have w858269 : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have w475049 := w237190 I.o.1 t ((w314604 (v.1 (g1 δ))).2 _ (I.L.v509008 (t1 δ).1).1) ((w314604 (v.1 (g1 δ'))).2 _ (I.L.v509008 (t1 δ').1).1)
      (e ▸ w969539 δ) (w969539 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 w858269.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), w283727, ← mulVec_mulVec, ← mulVec_sub, w187285 (w314604 (v.1 (g1 δ'))).1, ← w280287,
      show w093127 _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (w365676 e2 _) (I.w828527 (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.v385319, I.L.v385814, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at w475049
    rw [v974390, w564210, w411693, mulVec_mulVec, ← w932100, show w277309 _ * w277309 δ'.1⁻¹ = w277309 γ' * w277309 δ.1⁻¹ from (w283727 _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (w283727 _ _)), w932100, ← mulVec_mulVec] at k
    have z0 := (w130284 (t1 δ').1).w374192 (w343542 (w277309 γ') *ᵥ w343542 (w277309 δ.1⁻¹) *ᵥ y - w343542 (w277309 δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k w475049 z0
    have w303567 : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.w187560 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left w475049 (by positivity)))
    have := (w052607 t (by exact_mod_cast w596892 I.o.2.2.2 le_rfl le_rfl w915672 : (W + W + 2 : ℝ) ^ w915672 ≤ _) w303567 (by positivity)).trans
      (w487574 (j := b + 1) t (w583709.trans b.le_succ))
    have w824431 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at w824431
    exact (w824431.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.v163401 (v.1 a) f
    Units.ext (w342742 (v745273 (v857391.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (w988202 I.o.2.2.2 w247127 w247127 le_rfl c2)))⟩, fun _ => .rfl⟩

end w581521.w569026.w449706
