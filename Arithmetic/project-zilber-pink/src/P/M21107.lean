import P.M43630
import P.M72960
import P.M24189
import P.M12715
import P.M64142

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w608183.Ab
open Matrix
open L (w954675 w656176 w229411)
open w692049 (w962158 w277309)
open W (w039537 v200799 v699051)
open w209888 (w816164 v523025 w426908 w407988 v593690 v208596 w647417 v594145 w711653 w782148 w399240)
open w964983 (w731612)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {M N d d' : ℕ} {x y : w295602 D.n ℝ} {U : w508236 D.n} {a g : w476069 D.n} {γ : w473129 D.n}
  {Ξ w264715 : Set (w295602 D.n ℝ)} {δ : w476069 D.n × w476069 D.n}

theorem w528135 (g h : w476069 D.n) (y : w295602 D.n ℝ) : w039537 (g * h).1 y = w039537 g.1 (w039537 h.1 y) :=
  (congrArg (· *ᵥ y) (L.w932100 g.1 h.1)).trans (mulVec_mulVec _ _ _).symm
theorem w288143 (y : w295602 D.n ℝ) : w039537 (1 : w476069 D.n).1 y = y := (congrArg (· *ᵥ y) L.w261683).trans (one_mulVec y)
theorem w531089 (g : w476069 D.n) (y : w295602 D.n ℝ) : w039537 g⁻¹.1 (w039537 g.1 y) = y := by rw [← w528135, inv_mul_cancel, w288143]
theorem w344577 (γ : w473129 D.n) : w343542 (w858857 γ).1 = w656176 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w562879 (γ : w473129 D.n) (y : w295602 D.n ℝ) : w039537 (w858857 γ).1 y = v089970 γ y := congrArg (· *ᵥ y) (w344577 γ)
theorem v939934 (h : D.Hom D g.1) : D.v463352 D g.1 := ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _), rfl, h⟩
def w399875 (D : w063846) : Subgroup (w476069 D.n) where
  carrier := {g | D.Hom D g.1}
  one_mem' := ⟨fun x => by simp, fun y m => Set.mem_of_eq_of_mem (w288143 y) m⟩
  mul_mem' a b := ⟨w954675.mul a.1 b.1, fun y m => Set.mem_of_eq_of_mem (w528135 _ _ y) (a.2 _ (b.2 y m))⟩
  inv_mem' {g} a := ⟨w954675.v308409 a.1 g.mul_inv, fun y m => by
    obtain ⟨z, b, rfl⟩ := (L.w984431 (v939934 a)).2 m
    exact Set.mem_of_eq_of_mem (w531089 g z) b⟩
theorem w213170 : Q D ≤ w399875 D := inf_le_right.trans ((Subgroup.closure_le _).2 subset_rfl)
theorem w912113 (h : M ∣ N) : D.w499190 N ≤ D.w499190 M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem w893910 (h : γ ∈ D.w499190 M) (m : y ∈ D.X) : v089970 γ y ∈ D.X := (((w229411 D M).1 γ).1 h).1.2.le ⟨y, m, rfl⟩

def w409063 (δ : w476069 D.n × w476069 D.n) (y : w295602 D.n ℝ) : Prop := w039537 δ.1.1 y = y ∧ w039537 δ.2.1 y = y
def v231836 (δ : w476069 D.n × w476069 D.n) : Fin 2 → w427199 D.n ℚ := ![δ.1.1, δ.2.1]
theorem w409063.w391106 (h : w409063 δ y) (g : w476069 D.n) : w409063 (g * δ.1 * g⁻¹, g * δ.2 * g⁻¹) (w039537 g.1 y) :=
  ⟨by rw [w528135, w528135, w531089, h.1], by rw [w528135, w528135, w531089, h.2]⟩
theorem w308428 {v : w295602 D.n ℚ} : v ∈ w647417 (v231836 δ) ↔ ∀ j, v231836 δ j *ᵥ v = v := by
  simp only [w647417, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem w550562 {α : w427199 D.n ℚ} (h : ∀ v ∈ U, α *ᵥ v = v) (m : y ∈ w398963 U) : w039537 α y = y :=
  (L.w934931 (W := LinearMap.eqLocus (w343542 α).mulVecLin .id)).2 (fun v a => (L.w506176 _ v).trans (congrArg w729349 (h v a))) m
theorem w415315 : y ∈ w398963 (w647417 (v231836 δ)) ↔ w409063 δ y :=
  ⟨fun h => ⟨w550562 (fun _ a => w308428.1 a 0) h, w550562 (fun _ a => w308428.1 a 1) h⟩, fun h => L.w990276.2 fun φ => w308428.2
    (Fin.forall_fin_two.2 ⟨(L.w717446 φ _ y).symm.trans (congrArg (φ ∘ ·) h.1), (L.w717446 φ _ y).symm.trans (congrArg (φ ∘ ·) h.2)⟩)⟩
theorem w654492 (h : w409063 δ x) : y ∈ D.v460018 (w647417 (v231836 δ)) x ↔ y ∈ D.X ∧ w409063 δ y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (w415315.2 h)).trans w415315
theorem w013440 (h : x ∈ D.X) : D.w496948 ⊤ x := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
theorem v001279 : w398963 ⊤ ⊓ D.pp x = D.pp x := inf_eq_right.2 fun _ _ => L.w889875
theorem v397461 (s : v699051 D) (h : a ∈ w399875 D) (a1 : a ≠ 1) (n : D.w496948 U x) (f : ∀ v ∈ U, a.1 *ᵥ v = v) : D.w457948 U x < w293545 D.L D.y₀ := by
  by_contra c
  have t := w013440 n.1
  have t0 := w013440 (w964983.P.w350410 (D := D))
  have de : D.w457948 ⊤ D.y₀ = w293545 D.L D.y₀ := by rw [w063846.w457948, v001279]; rfl
  have b := L.w098722 t0 n.1
  have e : w398963 U ⊓ D.pp x = D.pp x := Submodule.eq_of_le_of_finrank_le inf_le_right (by
    have := L.w396689 t
    rw [v001279] at this
    rw [this, L.w396689 n]; omega)
  obtain ⟨J, w513829⟩ : ∃ J, J = ad D.L ℝ x := ⟨_, rfl⟩
  have w710860 : J ^ 3 = -J := w513829 ▸ (w964983.P.v749107 n.1).1
  have w494796 : w343542 a.1 * J = J := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec]
    exact w550562 f (inf_eq_right.1 e ⟨_, by rw [w513829]; rfl⟩)
  have dec : ∀ z, ∃ k p, z = k + J *ᵥ p ∧ ad D.L ℝ k * J = J * ad D.L ℝ k := fun z => ⟨z + J *ᵥ J *ᵥ z, -(J *ᵥ z),
    by rw [mulVec_neg, add_neg_cancel_right], (sub_eq_zero.1 (by
      rw [w513829, ← L.w343292, ← w513829, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_three', w710860, neg_mulVec, add_neg_cancel, L.w611040])).symm⟩
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ (w295602 D.n ℝ), ∀ c, c ∈ C ↔ ad D.L ℝ c * J = 0 :=
    ⟨LinearMap.ker (LinearMap.mulRight ℝ J ∘ₗ L.w447472 D.L ℝ), fun _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : w508236 D.n, ∀ c, c ∈ I ↔ w729349 c ∈ C :=
    ⟨(C.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  rcases s.2 I (fun z c m => by
    obtain ⟨k, p, e1, e2⟩ := dec (w729349 z)
    rw [hI, hC] at m ⊢
    rw [← L.w412362, e1, L.w512220, add_mulVec, L.w605519 (J *ᵥ p), mulVec_mulVec, m, zero_mulVec, neg_zero, add_zero, L.w343292, sub_mul,
      mul_assoc, mul_assoc, e2, ← mul_assoc (ad D.L ℝ (w729349 c)), m, mul_zero, zero_mul, sub_zero]) with rfl | rfl
  · refine a1 (Units.ext (ext_of_mulVec_single fun i => (sub_eq_zero.1 ((hI _).2 ((hC _).2 ?_))).trans (one_mulVec _).symm))
    obtain ⟨k, p, e1, e2⟩ := dec (w729349 (Pi.single i 1))
    rw [show ∀ u v : w295602 D.n ℚ, w729349 (u - v) = w729349 u - w729349 v from fun _ _ => funext fun _ => Rat.cast_sub _ _, ← L.w506176, e1, mulVec_add,
      mulVec_mulVec, w494796, add_sub_add_right_eq_sub, L.w550753, sub_mul, e2, sub_eq_zero, ← w494796, ← mul_assoc, ← L.w381899 h, mul_assoc, e2,
      mul_assoc]
  · have w367541 := (hC x).1 (L.w934931.2 (fun c m => (hI c).1 m) L.w889875)
    rw [← w513829] at w367541
    rw [pow_three, w367541, mul_zero, zero_eq_neg, w513829] at w710860
    have b' := L.w098722 t t0.1
    have z := L.w396689 t0
    rw [w063846.w457948.eq_1 D ⊤ x, v001279, w063846.pp, w710860, mulVecLin_zero, LinearMap.range_zero, finrank_bot] at b'
    rw [v001279, Nat.le_zero.1 b', mul_zero, Submodule.finrank_eq_zero, w063846.pp, LinearMap.range_eq_bot] at z
    exact s.1 (L.w128633 D.mem (ext_of_mulVec_single fun i => by rw [zero_mulVec]; exact LinearMap.congr_fun z _))

theorem w278307 : v523025 D Γ ∅ 0 := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, fun i => i.elim0, fun _ m => m.elim⟩
theorem w892461 (h : v523025 D Γ Ξ d) (s : w264715 ⊆ Ξ) (l : d ≤ d') : v523025 D Γ w264715 d' :=
  let ⟨m, U, x, e, a, b, c⟩ := h; ⟨m, U, x, e, a.trans l, b, fun y n => c y (s n)⟩
theorem v892633 (h : w426908 D Γ U x d) : v523025 D Γ (w059429 Γ (D.v460018 U x)) d :=
  ⟨1, fun _ => U, fun _ => x, fun _ => d, by simp, fun _ => h, fun _ m => ⟨0, m⟩⟩
theorem w357360 (h : v523025 D Γ Ξ d) (h' : v523025 D Γ w264715 d') : v523025 D Γ (Ξ ∪ w264715) (d + d') := by
  obtain ⟨m, U, x, e, a, b, c⟩ := h
  obtain ⟨m', U', x', e', a', b', c'⟩ := h'
  refine ⟨m + m', Fin.append U U', Fin.append x x', Fin.append e e', ?_, Fin.addCases (fun i => ?_) fun i => ?_, fun y n => n.elim
    (fun n => (c y n).elim fun i k => ⟨i.castAdd m', ?_⟩) fun n => (c' y n).elim fun i k => ⟨i.natAdd m, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  all_goals first | exact k | exact add_le_add a a' | apply b | apply b'
theorem w623366 {ι : Type} (s : Finset ι) {F : ι → Set (w295602 D.n ℝ)} (h : ∀ i ∈ s, v523025 D Γ (F i) d) :
    v523025 D Γ {y | ∃ i ∈ s, y ∈ F i} (s.card * d) := by
  induction s using Finset.cons_induction with
  | empty => exact w892461 w278307 (by simp) (Nat.zero_le _)
  | cons i s n k =>
    refine w892461 (w357360 (k fun j m => h j (Finset.mem_cons_of_mem m)) (h i (Finset.mem_cons_self _ _))) (fun y ⟨j, m, b⟩ => ?_)
      (by rw [Finset.card_cons, add_one_mul])
    exact (Finset.mem_cons.1 m).elim (fun e => .inr (e ▸ b)) fun m => .inl ⟨j, m, b⟩

variable (D) in
def v568754 (W : Set (w295602 D.n ℝ)) : Subgroup (w473129 D.n) where
  carrier := {γ | γ ∈ D.w499190 3 ∧ v089970 γ '' W = W}
  one_mem' := ⟨one_mem _, L.v834731 W⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [L.w963817, b.2, a.2]⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, (congrArg _ a.2.symm).trans (by rw [← L.w963817, inv_mul_cancel, L.v834731])⟩

variable (cn : w731612)
include cn
theorem w728312 (h : g ∈ w399875 D) {S : w427199 D.n ℤ} (e : g.1 = w277309 (1 + 3 • S)) : g ∈ (D.w499190 3).map w858857 := by
  have k := congrArg det (w954675.w825663 h.1 g.mul_inv)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (L.w084195 D.mem), e, w277309, ← Int.cast_det, ← Int.cast_mul] at k
  have k' := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, e'⟩ := (isUnit_iff_isUnit_det _).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  obtain rfl : w858857 γ = g := Units.ext (by rw [e, ← e']; rfl)
  exact ⟨γ, Subgroup.subset_closure ⟨w240050.K.w329596 cn (w344577 γ ▸ w240050.K.w011259 (v939934 h)),
    fun i j => ⟨S i j, by rw [e', add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩⟩, rfl⟩
theorem w312980 (m : x ∈ D.X) (w314287 : 0 < N) : ∃ t : Finset (w476069 D.n), t.card ≤ (3 * N ^ 2) ^ (D.n * D.n) ∧
    ∀ a ∈ w399875 D, w962158 N a.1 → w039537 a.1 x = x → a ∈ t := by
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  choose! A B hA hB using fun (a : w476069 D.n) (h : w962158 N a.1) => h.2.2
  have inj : Set.InjOn (fun a i j => (A a i j : ZMod (3 * N ^ 2))) {a ∈ w399875 D | w962158 N a.1 ∧ w039537 a.1 x = x} := fun a u b v e => by
    choose S hS using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    have w966260 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
    have e1 : b.1 = a.1 + (3 * N : ℚ) • w277309 (of S) := smul_right_injective _ w966260 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hS i j)
      simp only [smul_add, ← hA a u.2.1, ← hA b v.2.1]
      simp only [w277309, Matrix.add_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast at this
      linear_combination this)
    obtain ⟨γ, l, e2⟩ := w728312 cn (mul_mem (inv_mem u.1) v.1) (S := B a * of S) (by
      change _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_add, map_one, map_nsmul, map_mul, Units.val_mul, e1, mul_add, Units.inv_mul]
      change _ = 1 + 3 • (w277309 _ * w277309 _)
      rw [hB a u.2.1, coe_units_inv, mul_smul_comm, smul_mul_assoc, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat])
    have := congrArg Subtype.val (w964983.P.v456095 w229411 dvd_rfl m ⟨γ, l⟩ (by
      rw [← w562879, e2, w528135, v.2.2]
      exact (congrArg _ u.2.2.symm).trans (w531089 a x)))
    exact inv_mul_eq_one.1 (e2.symm.trans ((congrArg w858857 this).trans (map_one _)))
  have fin := Set.Finite.of_injOn (Set.mapsTo_univ _ _) inj Set.finite_univ
  refine ⟨fin.toFinset, (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fin.coe_toFinset.symm ▸ inj)).trans_eq ?_, fun a u v w => fin.mem_toFinset.2 ⟨u, v, w⟩⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

variable (up : w782148) (w357546 : w399240) {w r Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (E : v200799 D 3 w z Δ) (lv : w816164 D Γ M)
include up w357546 E lv
section
variable (n : D.w496948 U x) (pr : D.w457948 U x < w293545 D.L D.y₀) (dg : w407988 D (D.w499190 3) U x d)
include n pr dg
theorem w631445 (h : g ∈ w399875 D) (s : Finset (w473129 D.n)) (c : ∀ γ ∈ v568754 D (D.v460018 U x), ∃ a ∈ s, a ∈ D.w499190 3 ∧ g * w858857 (γ * a⁻¹) * g⁻¹ ∈ Γ.map w858857) :
    v523025 D Γ (w059429 Γ (w039537 g.1 '' D.v460018 U x)) (s.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  obtain ⟨Γ', h'⟩ : ∃ Γ' : Subgroup (w473129 D.n), ∀ γ, γ ∈ Γ' ↔ γ ∈ D.w499190 3 ∧ g * w858857 γ * g⁻¹ ∈ Γ.map w858857 :=
    ⟨D.w499190 3 ⊓ ((Γ.map w858857).comap (MulAut.conj g).toMonoidHom).comap w858857, fun _ => Iff.rfl⟩
  obtain ⟨q, q0, hq⟩ := w240050.K.conj cn w229411 (v939934 h)
  have l' : w816164 D Γ' (M * q) := ⟨Nat.mul_pos lv.1 q0, lv.2.1.mul_right q, fun β b => (h' β).2 ⟨w912113 (lv.2.1.mul_right q) b, by
    obtain ⟨β', b', e⟩ := hq M β b
    rw [← w344577, ← w344577, ← L.w932100, ← L.w932100] at e
    exact ⟨β', lv.2.2.1 b', eq_mul_inv_of_mul_eq (Units.ext (Matrix.map_injective Rat.cast_injective e))⟩⟩, fun β b => ((h' β).1 b).1⟩
  have u := up D w r z Δ Γ' _ U x d s E l' n dg fun γ a b =>
    (c γ ⟨a, b⟩).imp fun t k => ⟨k.1, (h' _).2 ⟨mul_mem a (inv_mem k.2.1), k.2.2⟩⟩
  obtain ⟨n', e1, e2, -⟩ := L.w748808 D D _ U x (v939934 h) n
  rw [show w039537 g.1 '' D.v460018 U x = _ from e1, mul_left_comm, ← mul_assoc]
  refine v892633 ⟨n', e2 ▸ pr, show v593690 (v208596 D Γ) (D.v460018 _ _) (D.w457948 _ _) _ from ?_⟩
  rw [e2, ← e1]
  intro k f hf
  obtain ⟨t, t0, e⟩ := u k _ fun i => (w357546 D).2.2 _ Γ Γ' k _ (v939934 h) (lv.2.2.2.trans (w912113 (one_dvd 3)))
    (l'.2.2.2.trans (w912113 (one_dvd 3))) (fun γ b => ((h' γ).1 b).2.imp fun γ' k => ⟨k.1, congrArg Units.val (mul_eq_of_eq_mul_inv k.2)⟩) (hf i)
  refine ⟨t, t0, Set.forall_mem_image.2 fun y m => ?_⟩
  have := e y m
  simp only [← mul_div_assoc, ← Finset.sum_div] at this
  refine (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ ?_)
  rw [show w926680.w871141 g.1 = (w343542 g.1).map Complex.ofReal from Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm]
  exact (w240050.K.w692588 cn (w240050.K.w011259 (v939934 h)) m.1).1
theorem w926195 (Ω : Finset (w476069 D.n ⧸ Γ.map w858857)) : ∀ 𝒜 : Set (w476069 D.n), (∀ g ∈ 𝒜, g ∈ w399875 D ∧ ∀ γ ∈ v568754 D (D.v460018 U x), ↑(w858857 γ * g) ∈ Ω) →
    v523025 D Γ {y | ∃ g ∈ 𝒜, y ∈ w039537 g⁻¹.1 '' D.v460018 U x} (Ω.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  classical
  refine Ω.strongInductionOn fun Ω ih 𝒜 h => ?_
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨g, m⟩
  · exact w892461 w278307 (by simp) (Nat.zero_le _)
  obtain ⟨P, hP⟩ : ∃ P : w476069 D.n ⧸ Γ.map w858857 → Prop, ∀ o, P o ↔ ∃ γ ∈ v568754 D (D.v460018 U x), ↑(w858857 γ * g) = o := ⟨_, fun _ => Iff.rfl⟩
  choose! c c1 c2 using fun o => (hP o).1
  have a := w631445 cn up w357546 E lv n pr dg (inv_mem (h g m).1) ((Ω.filter P).image fun o => (c o)⁻¹) fun γ b => by
    have p := (hP _).2 ⟨_, inv_mem b, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(h g m).2 _ (inv_mem b), p⟩), inv_mem (c1 _ p).1, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p).symm
  have b := ih (Ω.filter (¬ P ·)) (Finset.filter_ssubset.2 ⟨_, (h g m).2 1 (one_mem _), not_not.2 ((hP _).2 ⟨1, one_mem _, rfl⟩)⟩)
    {a ∈ 𝒜 | ¬ P a} fun a u => ⟨(h a u.1).1, fun γ v => Finset.mem_filter.2 ⟨(h a u.1).2 γ v, fun p => u.2 ((hP _).2
      ⟨_, mul_mem (inv_mem v) (c1 _ p), QuotientGroup.eq.2 (by
        simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p))⟩)⟩⟩
  refine w892461 (w357360 a b) (fun y ⟨a, u, v⟩ => (em (P a)).imp (fun p => ?_) fun p => ⟨a, ⟨u, p⟩, v⟩) ?_
  · obtain ⟨β, w747348, w583709⟩ := QuotientGroup.eq.1 (c2 _ p).symm
    rw [← (c1 _ p).2] at v
    obtain ⟨_, ⟨y, v, rfl⟩, rfl⟩ := v
    exact ⟨β, w747348, _, ⟨y, v, rfl⟩, by rw [← w562879, ← w562879, ← w528135, ← w528135, w583709, mul_assoc, mul_inv_cancel_right]⟩
  · rw [← add_mul, ← Finset.card_filter_add_card_filter_not (s := Ω) P]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right Finset.card_image_le _)
end
omit E lv

theorem w012699 (fx : w711653) : w307487 := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | w314287
  · exact w892461 w278307 (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have w042049 : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ w409063 (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => w059429 (D.w499190 (3 * N ^ 2)) (D.v460018 (w647417 (v231836 (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.w668408 (w647417 (v231836 (δ i))) (x i) ∧ w407988 D (D.w499190 3) (w647417 (v231836 (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => v231836 (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨w213170 (h1 _ g t).1, (h1 _ g t).2, v.1⟩, w213170 (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (w912113 (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, v523025 D Γ {y | ∃ δ, w409063 δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ w039537 g⁻¹.1 '' D.v460018 (w647417 (v231836 δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := w312980 cn m w314287
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, w409063 δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (w213170 (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (w213170 (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine w892461 (w623366 ((t ×ˢ t).filter fun δ => w409063 δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ w039537 g⁻¹.1 '' D.v460018 (w647417 (v231836 δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have w962180 := L.w115923 (d2 0).1
    refine w892461 (w926195 cn up w357546 E lv w962180 (v397461 E.pos.1 (w213170 (h1 _ _ u₀).1) (h _ _ u₀).2.1 w962180 fun _ a => w308428.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨w213170 (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ w042049 (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, w223984, y2⟩ := v.2.ge ((w654492 f).2 ⟨m, f⟩)
    have := ((w654492 f).1 w223984).2.w391106 (w858857 γ)
    rw [w562879, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (w295602 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ w409063 δ x ∧ (𝒢 δ).Nonempty) ∧
      w059429 (D.w499190 (3 * N ^ 2)) (D.v460018 (w647417 (v231836 δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 w838305 using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (w295602 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((w838305 _ (v i)).symm.trans (e.trans (w838305 _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((w357546 D).1 _).w220534 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((w654492 (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine w892461 (w623366 fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : w409063 δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (w838305 _ v).le ⟨1, one_mem _, _, (w654492 (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (w964983.P.v834731 _).symm⟩
  have := ((w654492 f).1 b).2.w391106 (w858857 γ)
  rw [w562879, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, w912113 (dvd_mul_right _ _) a, rfl⟩, _,
    (w654492 this).2 ⟨w562879 γ x ▸ w893910 a m, f.w391106 _⟩, by rw [_root_.mul_inv_rev, w528135, w531089]⟩
end w581521.w608183.Ab
