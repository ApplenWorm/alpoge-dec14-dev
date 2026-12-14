import P.M65459
import P.M23118
import P.M17408

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w771673
open Matrix Complex Filter Topology Metric w581521.E.w590302 w581521.Z.v080436 w581521.w240050.K
open w581521.L (w656176 w283727 w619373 w533388 w764984 w926741 w229411 w748808)
open w581521.E (w265173 w625294 v734540)
open w581521.w692049 (w277309 w962158)
open w581521.H (v481252)
open w581521.w234091 (w303234 w056596)
open w581521.w964983 (w731612 w379299)
open w581521.w964983.P (w902096 w963817 v834731)
open w581521.v783488 (w122178)
open w810138.F (w357546)
variable {l M N N' : ℕ} {D : w063846} {α β : w427199 D.n ℚ} {γ γ' : w473129 D.n} {B T W : Set (w295602 D.n ℝ)} {g : w427199 D.n ℝ} {U : w508236 D.n}
  {b y : w295602 D.n ℝ}

theorem v918387 (ir : D.w346320 B) (m : b ∈ B) (w034423 : B ⊆ D.X) {𝒞 : Set (Set (w295602 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, w810138.F.v556251 D.X D.w414667 Y) (h : ∀ f ∈ D.w414667, (∀ x ∈ ⋃₀ 𝒞, f x = 0) → ∀ x ∈ B, f x = 0) :
    ∃ Y ∈ 𝒞, B ⊆ Y := by
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact absurd (h 1 (w902096 D).one_mem (by simp) b m) one_ne_zero
  | @insert Y 𝒞 _ _ ih =>
    by_cases s : B ⊆ Y
    · exact ⟨Y, Set.mem_insert _ _, s⟩
    obtain ⟨x, p, q⟩ := Set.not_subset.1 s
    obtain ⟨f', a, c, d⟩ := (w278335.1 (cl Y (Set.mem_insert _ _))).2 x (w034423 p) q
    exact (ih (fun Z u => cl Z (Set.mem_insert_of_mem _ u)) fun f u v => (ir f' f a.1 u.1 (h _ ((w902096 D).mul_mem a u) fun x w =>
      mul_eq_zero.2 (((Set.sUnion_insert _ _).le w).imp (c x) (v x)))).resolve_left fun z => d (z x p)).imp
        fun Z u => ⟨Set.mem_insert_of_mem _ u.1, u.2⟩
def w884758 (T : Set (w295602 D.n ℝ)) : Set (w295602 D.n ℝ) := {x ∈ D.X | ∀ f ∈ {f ∈ D.w414667 | ∀ y ∈ T, f y = 0}, f x = 0}
theorem w111003 (h : y ∈ D.X) (m : y ∈ T) : y ∈ w884758 T := ⟨h, fun _ a => a.2 y m⟩
theorem w481649 (h : w810138.F.v556251 D.X D.w414667 W) (s : T ⊆ W) : w884758 T ⊆ W := fun x m => by_contra fun n =>
  let ⟨f, a, b, c⟩ := (w278335.1 h).2 x m.1 n; c (m.2 f ⟨a, fun y u => b y (s u)⟩)
theorem w458004 (h : w810138.F.v556251 D.X {f | ∃ k, D.w387038 N k f} W) : w056596 D N W := by
  obtain ⟨a, c⟩ := w278335.1 h
  refine ⟨w278335.2 ⟨a, fun y m n => (c y m n).imp fun f e => ⟨e.1.choose_spec.1, e.2⟩⟩, Set.Subset.antisymm ?_ fun _ => w884074⟩
  rintro _ ⟨γ, u, y, m, rfl⟩
  by_contra n
  obtain ⟨f, ⟨k, p⟩, q, r⟩ := c _ (w308752 u (a m)) n
  exact r (w054268 (Γ := D.w499190 N) p a q _ ⟨γ, u, y, m, rfl⟩)
theorem w333558 (h : B ⊆ D.X) : w059429 (D.w499190 N) B ⊆ D.X := by rintro _ ⟨γ, u, y, m, rfl⟩; exact w308752 u (h m)
theorem w297786 (u : γ ∈ D.w499190 N) (m : y ∈ w059429 (D.w499190 N) B) : v089970 γ y ∈ w059429 (D.w499190 N) B :=
  let ⟨δ, v, x, p, e⟩ := m; ⟨γ * δ, mul_mem u v, x, p, by rw [e, w963817]⟩
theorem w115802 : (w430843 γ * α * w430843 γ')⁻¹ = w430843 γ'⁻¹ * α⁻¹ * w430843 γ⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, show (w430843 γ)⁻¹ = w430843 γ⁻¹ from inv_eq_right_inv (w619373 γ).1,
    show (w430843 γ')⁻¹ = w430843 γ'⁻¹ from inv_eq_right_inv (w619373 γ').1]
theorem w712813 (γ γ' : w473129 D.n) (h : w962158 N α) : w962158 N (w430843 γ * α * w430843 γ') := by
  obtain ⟨w314287, d, A, A', a, a'⟩ := h
  have k : ∀ (γ γ' : w473129 D.n) {A α}, w277309 A = (N : ℚ) • α → w277309 (γ.1 * A * γ'.1) = (N : ℚ) • (w430843 γ * α * w430843 γ') := fun γ γ' A α e => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← e]
    exact (map_mul (w622489 _) _ _).trans (congrArg (· * _) (map_mul (w622489 _) _ _))
  have z : ∀ γ : w473129 D.n, (w430843 γ).det ≠ 0 := fun γ => (isUnit_det_of_right_inverse (w619373 γ).1).ne_zero
  exact ⟨w314287, by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero (z γ) d) (z γ'), _, _, k γ γ' a,
    (k γ'⁻¹ γ⁻¹ a').trans (congrArg _ w115802.symm)⟩
theorem w267713 (i : D.v463352 D α) (U : w508236 D.n) : (U.map α⁻¹.mulVecLin).map α.mulVecLin = U ∧
    (U.map α.mulVecLin).map α⁻¹.mulVecLin = U := by
  simp only [← Submodule.map_comp, ← mulVecLin_mul, mul_nonsing_inv _ (w823828 i), nonsing_inv_mul _ (w823828 i),
    mulVecLin_one, Submodule.map_id, and_self]
theorem w809413 (i : D.v463352 D α) : (U.map α.mulVecLin = ⊥ → U = ⊥) ∧ (U.map α.mulVecLin = ⊤ → U = ⊤) :=
  ⟨fun e => by rw [← (w267713 i U).2, e, Submodule.map_bot], fun e => top_unique (by
    rw [← (w267713 i U).2, e]; exact (w267713 i ⊤).2.ge.trans (Submodule.map_mono le_top))⟩
section
variable [Fact l.Prime] {ε : w427199 D.n ℚ_[l]} {j : ℕ}
theorem w092057 {A A' : Set (w427199 D.n ℚ)} (h : w083006 (l := l) A') (k : ∀ α ∈ A, ∃ γ γ', w430843 γ * α * w430843 γ' ∈ A') : w083006 (l := l) A :=
  h.imp fun j a α m => by
    obtain ⟨γ, γ', e⟩ := k α m
    have := w712813 γ⁻¹ γ'⁻¹ (a _ e)
    rwa [mul_assoc, mul_assoc _ (w430843 γ'), show w430843 γ' * w430843 γ'⁻¹ = 1 from (w619373 γ').1, mul_one, ← mul_assoc,
      show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 γ).2, one_mul] at this
theorem w759571 (h : γ ∈ D.w499190 (M * l ^ j)) : ‖v083616 ℚ_[l] (w430843 γ) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j ∧ ‖v083616 ℚ_[l] (w430843 γ)‖ ≤ 1 := by
  have z : ∀ A : w427199 D.n ℤ, ‖v083616 ℚ_[l] (w622489 _ A)‖ ≤ 1 := fun A => (w968726 zero_le_one).2 fun p q =>
    (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  obtain ⟨_, ⟨S, rfl⟩, e⟩ := w894007 (w234091.w825642 (dvd_mul_left _ M) (w751940 h))
  refine ⟨?_, z _⟩
  rw [show w430843 γ = _ from e, map_add, map_one, add_sub_cancel_left, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (z S)
theorem w504569 (h : γ ∈ D.w499190 (M * l ^ j)) (h' : γ' ∈ D.w499190 (M * l ^ j)) (a : α ∈ w265173 D l M) : w430843 γ * α * w430843 γ' ∈ w265173 D l M :=
  w492209 (w492209 (w573008 (Fact.out : l.Prime).pos (w234091.w912113 (dvd_mul_right _ _) h)) a)
    (w573008 (Fact.out : l.Prime).pos (w234091.w912113 (dvd_mul_right _ _) h'))
theorem w229976 (p : v921748 D ε) (h : γ ∈ D.w499190 (M * l ^ (j + 1))) (h' : γ' ∈ D.w499190 (M * l ^ (j + 1))) (a : α ∈ w627390 D M ε) :
    w430843 γ * α * w430843 γ' ∈ w627390 D M ε := by
  have e1 := (w968726 zero_le_one).2 p.2
  have k : ∀ γ ∈ D.w499190 (M * l ^ (j + 1)), ∀ γ' ∈ D.w499190 (M * l ^ (j + 1)), ∀ α, w732326 1 (ε + (1 - ε) * v734540 α) →
      w732326 1 (ε + (1 - ε) * v734540 (w430843 γ * α * w430843 γ')) := fun γ h γ' h' α a => by
    obtain ⟨n1, w570428⟩ := w759571 h
    obtain ⟨w074350, w809400⟩ := w759571 (inv_mem h)
    have i : v083616 ℚ_[l] (w430843 γ) * v083616 ℚ_[l] (w430843 γ⁻¹) = 1 := by rw [← map_mul, show w430843 γ * w430843 γ⁻¹ = 1 from (w619373 γ).1, map_one]
    have hm : L.w954675 D.L (v083616 ℚ_[l] (w430843 γ)) := w473014 _ (w287438 h).2.2.1
    change w732326 1 (ε + (1 - ε) * v083616 ℚ_[l] _)
    rw [map_mul, map_mul]
    generalize v083616 ℚ_[l] (w430843 γ) = G, v083616 ℚ_[l] (w430843 γ⁻¹) = G' at n1 w570428 w074350 w809400 i hm
    have i' := mul_eq_one_comm.1 i
    have c := w240050.w620167.w823596.v473848 (D := D) (S := ε) (T := G' * ε * G) (fun x => (p.1.2.1 x).symm) fun x => by
      rw [mul_assoc (G' * ε), hm x, ← mul_assoc (G' * ε), mul_assoc G' ε (ad _ _ _), p.1.2.1, ← mul_assoc G', hm.v308409 i,
        mulVec_mulVec, i', one_mulVec]
      simp only [mul_assoc]
    have s : G' * ε * G * (G' * ε * G) = G' * ε * G := by
      rw [mul_assoc _ G, ← mul_assoc G, ← mul_assoc G, i, one_mul, ← mul_assoc, mul_assoc G', p.1.1]
    have d : ‖ε - G' * ε * G‖ < 1 := by
      rw [show ε - G' * ε * G = -((G' - 1) * ε + G' * (ε * (G - 1))) by noncomm_ring, norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_le ((w962180 e1 _).trans w074350) ((w110838 w809400 _).trans
        ((w110838 e1 _).trans n1))).trans_lt (pow_lt_one₀ (norm_nonneg _) v385814 j.succ_ne_zero))
    have z : ε = G' * ε * G := by
      generalize G' * ε * G = ε' at c s d
      have := w338351 (w := -((ε - ε') * (ε - ε'))) (by rw [norm_neg]; exact (w110838 d.le _).trans_lt d) (ε - ε')
      rw [show (ε - ε') * (ε - ε') = ε - ε * ε' - ε * ε' + ε' by rw [mul_sub, sub_mul, sub_mul, p.1.1, s, ← c]; abel,
        show -(ε - ε * ε' - ε * ε' + ε') * (ε - ε') = -(ε - ε') by
          simp only [neg_mul, mul_sub, sub_mul, add_mul, mul_assoc, p.1.1, s, ← c]
          rw [← mul_assoc, p.1.1]; abel, add_neg_cancel, norm_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have z' : ε * G = G * ε := (congrArg (G * ·) z).symm ▸ by
      beta_reduce
      rw [← mul_assoc, ← mul_assoc, i, one_mul]
    rw [show (1 - ε) * (G * v083616 ℚ_[l] α * v083616 ℚ_[l] (w430843 γ')) = G * ((ε + (1 - ε) * v083616 ℚ_[l] α + -ε) * v083616 ℚ_[l] (w430843 γ')) by
      rw [add_neg_cancel_comm]; simp only [← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, z']]
    exact (w968726 zero_le_one).1 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ((w110838 w570428 _).trans ((w962180 (w759571 h').2 _).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((w968726 zero_le_one).2 a) ((norm_neg _).trans_le e1)))))))
  exact ⟨w504569 h h' a.1, k γ h γ' h' α a.2.1, by rw [w115802]; exact k _ (inv_mem h') _ (inv_mem h) _ a.2.2⟩
theorem w747752 (p : v921748 D ε) (h : γ ∈ D.w499190 (M * l ^ (j + 1))) (m : y ∈ D.X) (a : v893965 D M ε (v089970 γ y)) : v893965 D M ε y :=
  ⟨m, w092057 a.2.1 fun α u => ⟨γ, γ⁻¹, w229976 p h (inv_mem h) u.1, show v481252 D _ _ = _ by
    rw [w873907, w873907, w442933, w442933, w303234, show v481252 D α y = y from u.2]⟩, fun U t n n' => w092057 (a.2.2 _
      (w442933 γ y ▸ (w748808 D D _ U y (w287438 h) t.1).2.2.2.2 t) (mt (w809413 (w287438 h)).1 n) (mt (w809413 (w287438 h)).2 n'))
    fun α u => ⟨γ, γ⁻¹, w229976 p h (inv_mem h) u.1, by
      rw [← Submodule.map_comp, ← mulVecLin_mul, mul_assoc, show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 γ).2, mul_one, mulVecLin_mul,
        Submodule.map_comp, u.2]⟩⟩
theorem w448716 (c : M.Coprime l) (M0 : 0 < M) (w654583 : 3 ∣ M * l ^ j) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ
    {A | ∃ γ, (γ ∈ D.w499190 (M * l ^ j) ∧ ∀ y ∈ B, v089970 γ y ∈ B) ∧ A = w277309 γ.1 - 1}) :
    ∃ j₀, ∀ i, w059429 (D.w499190 (M * l ^ (j + j₀))) B ⊆ w059429 (D.w499190 (M * l ^ i)) B := by
  have le : Subgroup.closure {γ ∈ D.w499190 (M * l ^ j) | ∀ y ∈ B, v089970 γ y ∈ B} ≤ D.w499190 (M * l ^ j) :=
    (Subgroup.closure_le _).2 fun _ a => a.1
  obtain ⟨ε, e, H⟩ := E.w541783.w955998 D l _ (le.trans (w234091.w912113 w654583)) fun x => Submodule.span_mono
    (fun A => Exists.imp fun γ => And.imp_left fun a => Subgroup.subset_closure a) (s x)
  obtain ⟨j₀, h0⟩ := (v952861 (l := l) (‖(l : ℚ_[l])‖ ^ j) e).exists
  refine ⟨j₀, fun i => ?_⟩
  haveI : NeZero (M * l ^ i) := ⟨mul_ne_zero M0.ne' (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
  have st : ∀ γ ∈ Subgroup.closure {γ ∈ D.w499190 (M * l ^ j) | ∀ y ∈ B, v089970 γ y ∈ B}, ∀ y ∈ w059429 (D.w499190 (M * l ^ i)) B,
      v089970 γ y ∈ w059429 (D.w499190 (M * l ^ i)) B := fun γ a => by
    induction a using Subgroup.closure_induction with
    | mem γ a =>
      rintro _ ⟨δ, u, y, m, rfl⟩
      exact ⟨_, w155822 a.1 u, _, a.2 y m, by rw [← w963817, ← w963817, inv_mul_cancel_right]⟩
    | one => exact fun y m => by rwa [v834731]
    | mul γ δ _ _ p q => exact fun y m => by rw [w963817]; exact p _ (q y m)
    | inv γ a p =>
      obtain ⟨r, w575353, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
        (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom γ))
      rw [← map_pow, ← map_one (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom)] at hr
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w575353.ne'
      intro y m
      rw [show γ⁻¹ = (γ ^ (r + 1))⁻¹ * γ ^ r by group, w963817]
      refine w297786 (inv_mem (w784756 (pow_mem (le a) _) (w234091.w014140.2 (congrArg Units.val hr)))) ?_
      clear hr w575353
      induction r with
      | zero => rwa [pow_zero, v834731]
      | succ r ih => rw [pow_succ', w963817]; exact p _ ih
  rintro _ ⟨δ, u, y, m, rfl⟩
  obtain ⟨γ, a, d⟩ := H (v083616 ℚ_[l] (w430843 δ)) ⟨(δ.isUnit.map (w622489 _)).map _, w473014 _ (w287438 u).2.2.1⟩ ((w015743 e).1
    ((w759571 u).1.trans_lt (by rwa [pow_add, mul_comm]))) _ (pow_pos (w575353 (l := l)) i)
  rw [← inv_mul_cancel_right δ γ, w963817]
  refine w297786 ((w257436 (w858094 u) (w858094 (le a))).2 (w234091.w125699 fun p q => ?_)) (st γ a y (w884074 m))
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (Nat.isCoprime_iff_coprime.2 c).pow_right.mul_dvd (w234091.w917721 (w234091.w825642 (dvd_mul_right _ _) (w751940 (le a)))
    (w234091.w125699 (w234091.w825642 (dvd_mul_right _ _) (w751940 u))) p q) (w269440 (le_of_eq_of_le (congrArg norm ((Int.cast_sub _ _).trans
      (congrArg₂ _ (Rat.cast_intCast _).symm (Rat.cast_intCast _).symm))) (d p q).le))
end

variable (cn : w731612) (c : w122178 D)
include c
theorem w991796 (a : w379299 D g) (h : w810138.F.v556251 D.X D.w414667 W) : w810138.F.v556251 D.X D.w414667 {x ∈ D.X | g *ᵥ x ∈ W} :=
  w278335.2 ⟨fun _ m => m.1, fun y m n => let ⟨_, p, q, r⟩ := (w278335.1 h).2 _ (a.2 y m) fun z => n ⟨m, z⟩
    ⟨_, w342029 w764984 w926741 c a p, fun x u => q _ u.2, r⟩⟩
theorem w368188 {T' : Set (w295602 D.n ℝ)} (a : w379299 D g) (h : ∀ y ∈ T, g *ᵥ y ∈ w884758 T') (m : y ∈ w884758 T) : g *ᵥ y ∈ w884758 T' :=
  ⟨a.2 y m.1, fun f p => m.2 _ ⟨w342029 w764984 w926741 c a p.1, fun x u => (h x u).2 f p⟩⟩
include cn
theorem w854081 (h : B ⊆ D.X) : w056596 D N (w884758 (w059429 (D.w499190 N) B)) := ⟨⟨_, fun _ a => a.1, rfl⟩, Set.Subset.antisymm (by
  rintro _ ⟨γ, u, y, m, rfl⟩
  exact w368188 c (w818455 cn u) (fun x v => w111003 (w308752 u (w333558 h v)) (w297786 u v)) m) fun _ => w884074⟩
theorem w687318 (w924829 : F.w311857) (h : D.w496948 U y) : w810138.F.v556251 D.X D.w414667 (D.v460018 U y) := w278335.2 ⟨fun _ m => m.1, fun x m n => by
  have e := (w924829 D U y h).2.2.2.2.2.1
  obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem (mt (e x m).2 n)
  refine ⟨fun x => φ (D.co y x), ?_, fun x u => q ((e x u.1).1 u), p⟩
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.w384949.w568519 h.1
  obtain ⟨C, _, w236842, -⟩ := (cn D).2.2.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : w295602 D.n ℂ →L[ℂ] ℂ, ∀ v, μ v = φ (a.map ofReal *ᵥ v) :=
    ⟨(φ ∘ₗ (a.map ofReal).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  exact w964983.P.w887782 (w342029 w764984 w926741 c r' (f := fun x => μ (D.co D.y₀ x)) ⟨⟨μ, μ.differentiableOn, fun _ _ => rfl⟩,
    ‖μ‖ * C, 0, fun x m => by rw [pow_zero, mul_one]; exact μ.le_opNorm_of_le (w236842 x m).2.2.2.2⟩) fun x m => by
      beta_reduce
      rw [hμ, ← w624951.Q.w671750 r.1, mulVec_mulVec x, u, one_mulVec]⟩
theorem w059363 (w314287 : 0 < N') (ir : D.w346320 B) (m : b ∈ B) (w034423 : B ⊆ D.X) (a : w379299 D g) (cl : w056596 D N' W)
    (h : ∀ x ∈ B, g *ᵥ x ∈ w884758 (w059429 (D.w499190 N) W)) : ∃ γ ∈ D.w499190 N, ∀ x ∈ B, v089970 γ (g *ᵥ x) ∈ W := by
  obtain ⟨Q, _, r, r1, r2, -⟩ := w517735 w314287 le_rfl (le_refl (D.w499190 N))
  have a' := ((cn D).2.1 g a).1
  obtain ⟨_, ⟨q, rfl⟩, s⟩ := v918387 ir m w034423 (Set.finite_range fun q => {x ∈ D.X | g *ᵥ x ∈ {x ∈ D.X | w656176 ℝ (r q) *ᵥ x ∈ W}})
    (Set.forall_mem_range.2 fun q => w991796 c a (w991796 c (w818455 cn (r1 q)) cl.1)) fun f p z x u => by
      have := (h x u).2 _ ⟨w342029 w764984 w926741 c a' p, fun y v => z _ (by
        have w362432 := w333558 (w278335.1 cl.1).1 v
        obtain ⟨δ, d, w, w383109, rfl⟩ := v
        obtain ⟨q, e⟩ := r2 _ (inv_mem d)
        refine ⟨_, ⟨q, rfl⟩, a'.2 _ w362432, ?_⟩
        rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]
        exact ⟨w362432, cl.2.le ⟨_, inv_mem e, w, w383109, (w963817 _ _ _).symm.trans (congrArg (v089970 · w) (by group))⟩⟩)⟩
      beta_reduce at this
      rwa [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec] at this
  exact ⟨r q, r1 q, fun x u => (s u).2.2⟩
omit c

theorem v832321 (ch : v783488.w832119) (w925231 : w006228) (w959335 : w288750) (al : w655437) (w548667 : v286093) (w971534 : H.w204819.w721953) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132)
    (w331580 : F.w410663) (w236842 : w240050.w980100.w912355) (ta : w646979) (bu : w243012) (id : w660895) : w028297 := by
  intro D l _ M ε s w654583 cp d pl y j W ge w743629 my w974855
  obtain ⟨c, -⟩ := ch D
  have M0 : 0 < M := by omega
  have w314287 : ∀ i, 0 < M * l ^ i := fun i => mul_pos M0 (pow_pos (Fact.out : l.Prime).pos i)
  have w447294 := d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))
  obtain ⟨_, θ, 𝒯, hB⟩ := w925231 D _ (w314287 _) w447294
  obtain ⟨K, G⟩ := w161120 hB
  have w959335 := w959335 D _ _ θ 𝒯 (w314287 _) w447294 hB
  have w333408 := w458004 w743629.1
  have w943191 := (w278335.1 w333408.1).1
  have up : ∀ Y, w810138.F.v556251 D.X (w357546 θ) Y → w810138.F.v556251 D.X {f | ∃ k, D.w387038 (M * l ^ (j + 1)) k f} Y := fun Y =>
    Exists.imp fun T => And.imp_left fun a f m => by
      obtain ⟨k, P, p, -, rfl⟩ := a m
      exact ⟨_, v185148 G.w779923 G.w457948.2.2 p⟩
  have hW : w810138.F.w989219 D.X (w357546 θ) W := ⟨(w959335 W).2 w333408, w743629.2.1, fun Y Z p q => w743629.2.2 Y Z (up Y p) (up Z q)⟩
  have w511153 : ∀ h ∈ w357546 θ, (∃ y ∈ W, h y ≠ 0) → ∀ Z, w810138.F.v556251 D.X (w357546 θ) Z → (∀ y ∈ W, h y ≠ 0 → y ∈ Z) → W ⊆ Z :=
    fun h p ⟨y, q, r⟩ Z u v => (hW.2.2 Z {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} u ⟨_, Set.singleton_subset_iff.2 p, rfl⟩
      fun x m => (ne_or_eq (h x) 0).imp (v x m) fun k => ⟨w943191 m, fun f e => e ▸ k⟩).resolve_right fun k => r ((k q).2 h rfl)
  have om : ∀ {B T : Set (w295602 D.n ℝ)} {N}, B ⊆ T → w059429 (D.w499190 N) B ⊆ w059429 (D.w499190 N) T := fun e x ⟨γ, p, y, q, r⟩ => ⟨γ, p, y, e q, r⟩
  have step : ∀ B b, D.w346320 B → b ∈ B → B ⊆ W → ∀ α : w427199 D.n ℚ, (∃ j' W', w734571 D (M * l ^ (j + 1 + j')) W' ∧
      w059429 (D.w499190 (M * l ^ (j + 1))) W' = W ∧ v481252 D α '' W' ⊆ W) → ∃ γ ∈ D.w499190 (M * l ^ (j + 1)), ∀ x ∈ B, v481252 D (α * w430843 γ) x ∈ W :=
    fun B b ir m le α ⟨j', W', p, q, r⟩ => (w059363 cn c (w314287 _) ir m (le.trans w943191) (w011259 w597340) (w458004 p.1) fun x u =>
      Set.mem_of_eq_of_mem (w129485 x) (w111003 (w943191 (le u)) (q.ge (le u)))).imp fun γ e => ⟨e.1, fun x u =>
        r ⟨_, e.2 x u, by rw [w873907, w442933, show w343542 1 *ᵥ x = x from w129485 x]⟩⟩
  obtain ⟨B, h, U, w747348, w583709, w462446, w810668, ir, w355749, Γ, -, 𝓡, st, w165243, w084346⟩ := w971534 D _ _ θ 𝒯 (w314287 _) w447294 hB W hW
  obtain ⟨-, -, b, w841755, -⟩ := w810668 _ w462446.choose_spec.1 w462446.choose_spec.2
  obtain ⟨t, sub, lc⟩ := w355749 b w841755
  have w034423 := w747348.trans w943191
  have least : ∀ U' y', B ⊆ D.v460018 U' y' → D.v460018 U b ⊆ D.v460018 U' y' := fun U' y' le x m => ⟨m.1, by_contra fun n => by
    obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem n
    obtain ⟨z, u, e⟩ := H.w204819.w233520 w497427 t.1 m
    have := w084346 (fun x => (φ (x - y') : ℝ)) (Set.mem_of_eq_of_mem (funext fun x => by
        rw [LinearMap.pi_apply_eq_sum_univ]; simp [v337716]) (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (sub_mem (w165243 i)
      (𝓡.algebraMap_mem (y' i))) (𝓡.algebraMap_mem (φ fun j => if i = j then 1 else 0 : ℝ)))) b
      (fun γ v => ofReal_eq_zero.2 (q (le (st γ v b w841755)).2)) b w841755 z u 1 (one_mem _)
    rw [v834731, ← e] at this
    exact p (ofReal_eq_zero.1 this)⟩
  have one : ∀ α U' y', D.v463352 D α → D.w496948 U' y' → (∀ x ∈ B, v481252 D α x ∈ w059429 (D.w499190 (M * l ^ (j + 1))) (D.v460018 U' y')) →
      ∃ γ ∈ D.w499190 (M * l ^ (j + 1)), D.v460018 U b ⊆ v481252 D (w430843 γ * α)⁻¹ '' D.v460018 U' y' ∧ U ≤ U'.map (w430843 γ * α)⁻¹.mulVecLin :=
    fun α U' y' i n e => by
    obtain ⟨_, ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩, le⟩ := v918387 ir w841755 w034423 ((((w331580 D U' y' n).1 _ Set.inter_subset_right
      ((isCompact_closedBall (v481252 D α b) 1).inter_right (w764984 _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y =>
        ∃ γ ∈ D.w499190 (M * l ^ (j + 1)), Y = v089970 γ '' D.v460018 U' y')).image fun Y => {x ∈ D.X | w343542 α *ᵥ x ∈ Y}) (by
      rintro _ ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩
      obtain ⟨_, p, q⟩ := w731930 u n
      exact w991796 c (w011259 i) (q ▸ w687318 cn c w924829 p)) fun f p z => lc f p.1 (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((continuous_const.matrix_mulVec continuous_id :
        Continuous (v481252 D α)).continuousAt.preimage_mem_nhds (closedBall_mem_nhds (v481252 D α b) one_pos))] with x p q
      obtain ⟨γ, u, w, w383109, r⟩ := e x p
      exact z x ⟨_, ⟨_, ⟨⟨⟨γ, (((w229411 D _).1 γ).1 u).1, rfl⟩, _, ⟨w, w383109, r.symm⟩, q, w430380 i (w034423 p)⟩, γ, u, rfl⟩, rfl⟩,
        w034423 p, w, w383109, r.symm⟩)
    have i' := w846888 (w287438 (inv_mem u)) i
    obtain ⟨p, q, -⟩ := w748808 D D _ U' y' (w886663 i') n
    have k := least _ _ fun x v => q.le (let ⟨w, w383109, r⟩ := (le v).2; ⟨w, w383109, show v481252 D _ w = x by
      rw [← w303234 γ w, r, ← w442933, show w343542 α *ᵥ x = v481252 D α x from rfl, ← w873907, ← w873907, mul_assoc,
        nonsing_inv_mul _ (w823828 i'), w129485]⟩)
    exact ⟨γ⁻¹, inv_mem u, k.trans q.ge, ((w485162 D U b).2 t).2.2 _ _ p k⟩
  by_cases top : U = ⊤
  · obtain ⟨B₁, h₁, U₁, c1, c2, w915672, w905775, w868502, w550517, w097175⟩ := w548667 D _ _ θ 𝒯 (w314287 _) w447294 hB W hW
    obtain ⟨-, -, b₁, m₁, -⟩ := w905775 _ w915672.choose_spec.1 w915672.choose_spec.2
    obtain ⟨γ, u, -, le⟩ := one 1 U₁ b₁ w597340 (w550517 _ m₁).1.1 fun x v => Set.mem_of_eq_of_mem (w129485 x) (w511153 _ c2 w915672 _
      (al D _ _ θ 𝒯 (w314287 _) w447294 hB _ _ (w550517 _ m₁).1.1).1.1 (fun y p q => om (w550517 _ m₁).2 (w905775 y p q)) (w747348 v))
    obtain rfl := (w809413 (w886663 (w846888 (w287438 u) w597340))).2 (top_unique (top.ge.trans le))
    obtain ⟨j₀, dp⟩ := w448716 (B := B₁) cp M0 w447294 fun x => by
      obtain ⟨m, a, γ, p, e⟩ := w097175 x trivial
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, p i, rfl⟩)
    have x1 := c1.trans w943191
    have cl := w854081 cn c (N := M * l ^ (j + 1 + j₀)) x1
    have s1 : ∀ x ∈ B₁, x ∈ w884758 (w059429 (D.w499190 (M * l ^ (j + 1 + j₀))) B₁) := fun x v => w111003 (x1 v) (w884074 v)
    refine w092057 (w187647 w236842 ta bu id s M0 cp (w447294.trans (mul_dvd_mul_left M (pow_dvd_pow l (Nat.le_add_right _ _)))) cl
      ⟨_, s1 _ m₁⟩ fun e => w974855 (w943191.antisymm (e.ge.trans (w481649 w333408.1 ((dp _).trans ((om c1).trans w333408.2.le)))))) fun α m => ?_
    obtain ⟨γ, u, e⟩ := step B₁ b₁ w868502 m₁ c1 α m.2
    obtain ⟨γ', u', e'⟩ := w059363 cn c (w314287 _) w868502 m₁ x1 (w011259 (w846888 (w998394 m.1.1) (w287438 u))) cl fun x v => w511153 _ c2 w915672 _
      ((w959335 _).2 (w854081 cn c (w278335.1 cl.1).1)) (fun y p q => w111003 (w943191 p) (om s1 (w905775 y p q))) (e x v)
    have un := w504569 u' u m.1.1
    replace e' : ∀ x ∈ B₁, v481252 D (w430843 γ' * α * w430843 γ) x ∈ w884758 (w059429 (D.w499190 (M * l ^ (j + 1 + j₀))) B₁) := fun x v => by
      rw [mul_assoc, w873907, w442933]; exact e' x v
    refine ⟨γ', γ, un, Set.image_subset_iff.2 fun x v => w368188 c (w011259 (w998394 un)) (fun y p => ?_) v⟩
    generalize w430843 γ' * α * w430843 γ = β at un e'
    obtain ⟨i, hi⟩ := (v952861 (l := l) (‖v083616 ℚ_[l] β‖ * ‖v083616 ℚ_[l] β⁻¹‖) (pow_pos (w575353 (l := l)) (j + 1 + j₀))).exists
    obtain ⟨δ, o, w, w383109, rfl⟩ := dp i p
    have uβ := w823828 (w998394 un)
    obtain ⟨δ', o', e1⟩ := w789942 cp (w492209 (w492209 un (show w430843 δ ∈ w265173 D l M from w573008 (Fact.out : l.Prime).pos
        (w234091.w912113 (dvd_mul_right _ _) o))) (w203602 un)) (j := j + 1 + j₀) (by
      rw [show v083616 ℚ_[l] (β * w430843 δ * β⁻¹) - 1 = v083616 ℚ_[l] β * ((v083616 ℚ_[l] (w430843 δ) - 1) * v083616 ℚ_[l] β⁻¹) by
        rw [sub_mul, mul_sub, one_mul, ← map_mul _ β β⁻¹, mul_nonsing_inv _ uβ, map_one, map_mul, map_mul, mul_assoc]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (w759571 o).1 (norm_nonneg _))) (norm_nonneg _)).trans ((mul_left_comm _ _ _).trans_le hi.le)))
    exact cl.2.le ⟨δ', o', _, e' w w383109, show v481252 D β _ = _ by
      rw [← w442933, ← w442933, ← w873907, ← w873907, e1, nonsing_inv_mul_cancel_right _ _ uβ]⟩
  have w623820 := w511153 _ w583709 w462446 _ (al D _ _ θ 𝒯 (w314287 _) w447294 hB _ _ t.1).1.1 fun y p q => om sub (w810668 y p q)
  obtain ⟨γ₀, u₀, y₀, m₀, rfl⟩ := w623820 my
  replace ge := w747752 pl u₀ m₀.1 ge
  have key : ∀ α ∈ w627390 D M ε, (∃ j' W', w734571 D (M * l ^ (j + 1 + j')) W' ∧ w059429 (D.w499190 (M * l ^ (j + 1))) W' = W ∧
      v481252 D α '' W' ⊆ W) → ∃ γ' γ, w430843 γ' * α * w430843 γ ∈ w627390 D M ε ∧ v481252 D (w430843 γ' * α * w430843 γ) y₀ ∈ D.v460018 U b ∧
        U.map (w430843 γ' * α * w430843 γ).mulVecLin = U := fun α m a => by
    obtain ⟨γ, u, e⟩ := step B b ir w841755 w747348 α a
    obtain ⟨γ', u', p, q⟩ := one _ U b (w846888 (w998394 m.1) (w287438 u)) t.1 fun x v => w623820 (e x v)
    have i := w998394 (w504569 u' u m.1)
    rw [← mul_assoc] at p q
    obtain ⟨w, w383109, e⟩ := p m₀
    exact ⟨γ', γ, w229976 pl u' u m, by rwa [← e, ← w873907, mul_nonsing_inv _ (w823828 i), w129485],
      (congrArg _ (Submodule.eq_of_le_of_finrank_le q (Submodule.finrank_map_le _ _))).trans (w267713 i U).1⟩
  by_cases bot : U = ⊥
  · have e : ∀ x ∈ D.v460018 U b, x = b := fun x v => sub_eq_zero.1 ((L.w934931 (W := ⊥)).2 (fun a p => by
      rw [show a = 0 from bot.le p]; exact funext fun _ => Rat.cast_zero) v.2)
    exact w092057 ge.2.1 fun α m => (key α m.1 m.2).imp fun _ => Exists.imp fun _ a => ⟨a.1, (e _ a.2.1).trans (e _ m₀).symm⟩
  · exact w092057 (ge.2.2 U (((w485162 D U b).2 t).1 _ m₀) bot top) fun α m => (key α m.1 m.2).imp fun _ =>
      Exists.imp fun _ a => ⟨a.1, a.2.2⟩

end w581521.w209888.w771673
