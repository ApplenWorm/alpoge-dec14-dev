import P.M70619

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091
open Matrix Module w581521.L
variable {D : w063846} {U U' V W : w508236 D.n} {u u' : ℕ → w427199 D.n ℤ}

theorem w364273 (h : ∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ W) {y z : w295602 D.n w691908} (a : y ∈ w986635 U) (b : z ∈ w986635 V) :
    ad D.L w691908 y *ᵥ z ∈ w986635 W := by
  rw [w605519]
  refine neg_mem (v904578 (fun x c => ?_) y a)
  rw [w605519, w418018]
  exact neg_mem (w100415 (h x c) b)
theorem w864304 {y : w295602 D.n w691908} : y ∈ w986635 (D.w481399 U) ↔ ∀ x ∈ w986635 U, ad D.L w691908 x *ᵥ y = 0 :=
  ⟨fun h _ a => w936205 (w364273 (fun x b _ c => w860166.1 c x b) a h),
    fun h φ => w860166.2 fun x a => w239947 (by rw [← w418018]; exact h _ (w690374.2 a)) φ⟩
def w065835 (D : w063846) (U : w508236 D.n) : w508236 D.n :=
  ⨅ x ∈ U, LinearMap.ker (replicateRow (Fin 1) (w825663 D.L ℚ *ᵥ x)).mulVecLin
theorem w502014 {z : w295602 D.n ℚ} : z ∈ w065835 D U ↔ ∀ x ∈ U, v027078 D z x = 0 := by
  simp only [w065835, Submodule.mem_iInf, LinearMap.mem_ker, v027078, dotProduct_comm z]
  exact forall₂_congr fun _ _ => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
theorem w228024 (φ : w691908 →ₗ[ℚ] ℚ) (y : w295602 D.n w691908) (x : w295602 D.n ℚ) : φ (v027078 D y (w342685 x)) = v027078 D (φ ∘ y) x := by
  rw [v027078, v027078, w549512, w016542, dotProduct_comm, dotProduct_comm (φ ∘ y)]
  exact congrFun (w610057 φ (replicateRow (Fin 1) (w825663 D.L ℚ *ᵥ x)) y) 0
theorem w500024 {y : w295602 D.n w691908} : y ∈ w986635 (w065835 D U) ↔ ∀ x ∈ w986635 U, v027078 D y x = 0 := by
  refine ⟨fun h x a => ?_, fun h φ => w502014.2 fun x a => by rw [← w228024, h _ (w690374.2 a), map_zero]⟩
  have := v904578 (g := replicateRow (Fin 1) y * w825663 D.L w691908) (W := ⊥) (fun z b => by
    rw [← mulVec_mulVec]
    exact funext fun _ => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      (w228024 φ y z).trans (w502014.1 (h φ) z b)) x a
  rw [← mulVec_mulVec] at this
  exact congrFun this 0
theorem w571171 {N : ℕ} {v : w427199 D.n ℤ} :
    D.v547096 U N v ↔ 0 < N ∧ ∀ x, w277309 v *ᵥ x ∈ U ∧ ((N : ℚ) • (1 : w427199 D.n ℚ) - w277309 v) *ᵥ x ∈ w065835 D U := by
  have e : ∀ a, ((N : ℚ) • (1 : w427199 D.n ℚ) - w277309 v) *ᵥ w684624 a = (N : ℚ) • w684624 a - w684624 (v *ᵥ a) := fun a => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, w680328]
  refine and_congr_right fun _ => ⟨fun h x => w265827 (U := ⊤) (W := U.comap (w277309 v).mulVecLin ⊓
    (w065835 D U).comap ((N : ℚ) • (1 : w427199 D.n ℚ) - w277309 v).mulVecLin) (fun a _ => ⟨?_, ?_⟩) trivial, fun h a => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ∈ U) (w680328 v a)).mp (h a).1
  · exact (congrArg (· ∈ w065835 D U) (e a)).mpr (w502014.2 (h a).2)
  · exact (congrArg (· ∈ U) (w680328 v a)).mpr (h _).1
  · exact w502014.1 (e a ▸ (h _).2)
theorem w229290 {N : ℕ} (h : D.v699124 U N) : ∃ v, D.v547096 U N v := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  refine ⟨of fun i j => b j i, w571171.2 ⟨h.1, fun x => ?_⟩⟩
  rw [pi_eq_sum_univ' x, mulVec_sum, mulVec_sum]
  refine ⟨sum_mem fun j _ => ?_, sum_mem fun j _ => ?_⟩ <;> rw [mulVec_smul] <;> refine Submodule.smul_mem _ _ ?_
  · rw [mulVec_single_one]; exact p j
  · refine (congrArg (· ∈ w065835 D U) (funext fun i => ?_)).mp (w502014.2 (q j))
    by_cases e : i = j <;> simp [w684624, e]
theorem w997667 {N : ℕ} {v : w427199 D.n ℤ} (h : D.v547096 U N v) : U ⊓ w065835 D U ≤ ⊥ := fun z ⟨a, b⟩ =>
  eq_zero_of_mulVec_eq_zero (w084195 D.mem) (funext fun i => by
    have e := w502014.1 ((w571171.1 h).2 (Pi.single i 1)).2 z a
    have e' := w502014.1 b _ ((w571171.1 h).2 (Pi.single i 1)).1
    rw [v027078, w198395] at e'
    rw [v027078, sub_mulVec, sub_dotProduct, e', sub_zero, smul_mulVec, one_mulVec, smul_dotProduct, single_dotProduct, one_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h.1.ne'))

theorem k : K := fun D u u' w U U' h => by
  have g := (w304861 w.c).1 h
  refine ⟨v894845 w.i g, fun V V' h' => ?_, w150641 w.c fun x a => ?_, (w304861 w.symm.c).2 fun y a => w864304.2 fun x b => ?_,
    fun r => ?_⟩
  · have g' := (w304861 w.c).1 h'
    refine ⟨(w304861 w.c).2 fun y a => w801715 (g y (w683912 inf_le_left a)) (g' y (w683912 inf_le_right a)),
      w150641 w.c fun x a => ?_⟩
    obtain ⟨b, p, c, q, rfl⟩ := Submodule.mem_sup.1 a
    rw [map_add, mulVec_add]
    exact add_mem (w683912 le_sup_left (g _ (w690374.2 p))) (w683912 le_sup_right (g' _ (w690374.2 q)))
  · refine (Submodule.span_le (p := (((w986635 (D.w107538 U')).comap (v080706 u).mulVecLin).restrictScalars ℚ).comap w342685)).2 ?_ a
    rintro _ ⟨b, p, c, q, rfl⟩
    show v080706 u *ᵥ w342685 _ ∈ w986635 _
    rw [← w016542, ← w418018, w.h.w059037]
    refine w364273 (fun x a x' b => ?_) (g _ (w690374.2 p)) (g _ (w690374.2 q))
    exact Submodule.subset_span ⟨x, a, x', b, rfl⟩
  · rw [← w.symm.w136914 x, ← w.symm.h.w059037, w864304.1 a _ (g x b), mulVec_zero]
  have g' := (v037707 w.i g r).1
  refine ⟨(w304861 w.symm.c).2 g', fun N v N' p d => ?_⟩
  obtain ⟨t, q⟩ := w229290 d
  obtain ⟨w069785, p⟩ := w571171.1 p
  obtain ⟨w797555, q'⟩ := w571171.1 q
  have z : (N' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w797555.ne'
  have s : ∀ x, ((N / N' : ℚ) • w277309 t) *ᵥ x ∈ U' ∧ ((N : ℚ) • (1 : w427199 D.n ℚ) - (N / N' : ℚ) • w277309 t) *ᵥ x ∈ w065835 D U' := fun x => by
    rw [show (N : ℚ) • (1 : w427199 D.n ℚ) = (N / N' : ℚ) • (N' : ℚ) • 1 by rw [smul_smul, div_mul_cancel₀ _ z], ← smul_sub,
      smul_mulVec, smul_mulVec]
    exact ⟨U'.smul_mem _ (q' x).1, Submodule.smul_mem _ _ (q' x).2⟩
  have e : v080706 (fun M => u M * v * u' M) = w693447 ((N / N' : ℚ) • w277309 t) := mulVec_injective (funext fun y => by
    rw [w001372, w001372, w302944, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero]
    refine w936205 (w683912 (w997667 q) (w801715 (sub_mem (g _ (w100415 (fun x _ => (p x).1) (w420314 _)))
      (w100415 (fun x _ => (s x).1) (w420314 _))) ?_))
    have a := sub_mem (w100415 (fun x _ => (s x).2) (w420314 y)) (w500024.2 fun x b => (congrArg _ (w.w136914 x).symm).trans
      ((w.k _ _).trans (w500024.1 (w100415 (fun x _ => (p x).2) (w420314 (v080706 u' *ᵥ y))) _ (g' x b))))
    rwa [map_sub, map_sub, map_smul, w035830, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      mulVec_sub, mulVec_smul, w.w136914, sub_sub_sub_cancel_left] at a)
  obtain ⟨v', ev⟩ := w490111 ((w.c.mul (.const v)).mul w.symm.c) e
  refine ⟨v', w571171.2 ⟨w069785, ev ▸ s⟩, (w660785 w.c w.c).2 ?_⟩
  rw [← ev, ← e, w001372, w001372, w302944, mul_assoc, w.symm.i, mul_one]

end w581521.w234091
