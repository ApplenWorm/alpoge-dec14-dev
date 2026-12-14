import P.M38277
import P.M54676

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem w343672 {U : Submodule k V} {U' : Submodule k V'} {u : V} {q : V'} (hu : u ∈ U) (hq : q ∈ U') :
    u ⊗ₜ[k] q ∈ box U U' := Submodule.apply_mem_map₂ (TensorProduct.mk k V V') hu hq

theorem w866021 {U : Submodule k V} {U' : Submodule k V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ U, ∀ q ∈ U', p (u ⊗ₜ[k] q)) (add : ∀ s t, p s → p t → p (s + t)) {s : V ⊗[k] V'}
    (hs : s ∈ box U U') : p s := by
  refine Submodule.iSup_induction _ (motive := p) hs ?_ ?_ add
  · rintro u _ ⟨q, hq, rfl⟩
    exact tmul u u.2 q hq
  · simpa using tmul 0 U.zero_mem 0 U'.zero_mem

theorem w570544 {U W : Submodule k V} {U' W' : Submodule k V'} (h : U ≤ W) (h' : U' ≤ W') : box U U' ≤ box W W' :=
  Submodule.map₂_le_map₂ h h'

theorem w537175 (s : V ⊗[k] V') : s ∈ box (⊤ : Submodule k V) (⊤ : Submodule k V') := by
  induction s using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul u q => exact w343672 trivial trivial
  | add s t hs ht => exact Submodule.add_mem _ hs ht

theorem w083360 {A : Set V} {A' : Set V'} {u : V} {q : V'} (hu : u ∈ A) (hq : q ∈ A') :
    u ⊗ₜ[k] q ∈ w903181 k A A' := AddSubgroup.subset_closure ⟨u, hu, q, hq, rfl⟩

theorem w564769 {A : Set V} {A' : Set V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ A, ∀ q ∈ A', p (u ⊗ₜ[k] q)) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (neg : ∀ s, p s → p (-s)) {s : V ⊗[k] V'} (hs : s ∈ w903181 k A A') : p s := by
  induction hs using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨u, hu, q, hq, rfl⟩ := h; exact tmul u hu q hq
  | zero => exact zero
  | add s t _ _ hs ht => exact add s t hs ht
  | neg s _ hs => exact neg s hs

theorem w651942 {A B : Set V} {A' B' : Set V'} (h : A ⊆ B) (h' : A' ⊆ B') : w903181 k A A' ≤ w903181 k B B' :=
  AddSubgroup.closure_mono (Set.image2_subset h h')

variable {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}

theorem w086365 (h : w430315 b ν e) : ν 0 = 0 := by
  have := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at this
  rw [this]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le

theorem w122085 (h : w430315 b ν e) (c : k) (l : Fin r) : ν (c • e l) = b c := by
  classical
  have := h (Pi.single l c)
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun m _ => ?_) ?_
  · by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  · simpa using Finset.le_sup (f := fun m => b ((Pi.single l c : Fin r → k) m)) (Finset.mem_univ l)

theorem w843165 (h : w430315 b ν e) (l : Fin r) : ν (e l) = 1 := by simpa using w122085 h 1 l

theorem w927731 (h : w430315 b ν e) (a : Fin r → k) (l : Fin r) : b (a l) ≤ ν (∑ m, a m • e m) := by
  rw [h a]
  exact Finset.le_sup (f := fun m => b (a m)) (Finset.mem_univ l)

theorem w942553 (h : w430315 b ν e) : LinearIndependent k e := by
  rw [Fintype.linearIndependent_iff]
  intro a ha l
  have := w927731 h a l
  rw [ha, w086365 h] at this
  simpa using this

end Linear

theorem w309752 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  unfold w553964
  rw [NNReal.coe_mul, Real.log_mul (by simpa using hx) (by simpa using hy)]
  ring

theorem w814998 (x : ℝ≥0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  unfold w553964
  rw [NNReal.coe_pow, Real.log_pow]
  ring

theorem w876856 {x y : ℝ≥0} (hx : x ≠ 0) (h : x ≤ y) : w553964 y ≤ w553964 x :=
  neg_le_neg (Real.log_le_log (by simpa using pos_iff_ne_zero.2 hx) (by exact_mod_cast h))

theorem w094607 : w553964 1 = 0 := by simp [w553964]

theorem w847496 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ w553964 x :=
  neg_nonneg.2 (Real.log_nonpos x.2 (by exact_mod_cast h))

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem w406714 (D : Derivation k F F) (i : ℕ) (u q : F) : w656176 D i (u ⊗ₜ[k] q) = u * D^[i] q := by
  simp [w656176, Module.End.pow_apply]

theorem w084661 (D : Derivation k F F) (i : ℕ) (f : F) (s : F ⊗[k] F) : w656176 D i (f • s) = f * w656176 D i s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => rw [smul_tmul', w406714, w406714, smul_eq_mul, mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]

theorem w069638 {D : Derivation k F F} {i : ℕ} {s : F ⊗[k] F} : s ∈ w684590 D i ↔ ∀ j < i, w656176 D j s = 0 := by
  simp [w684590, Submodule.mem_iInf]

theorem w921236 (D : Derivation k F F) : w684590 D 0 = ⊤ := by
  ext s
  simp [w069638]

theorem w527055 (D : Derivation k F F) (i : ℕ) : w684590 D (i + 1) = w684590 D i ⊓ LinearMap.ker (w656176 D i) := by
  ext s
  simp only [w069638, Submodule.mem_inf, LinearMap.mem_ker, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), h i (Or.inr rfl)⟩,
    fun h j hj => hj.elim (h.1 j) fun e => e ▸ h.2⟩

theorem w454684 (D : Derivation k F F) {i j : ℕ} (h : i ≤ j) : w684590 D j ≤ w684590 D i :=
  fun _ hs => w069638.2 fun m hm => w069638.1 hs m (hm.trans_le h)

theorem w119205 {D : Derivation k F F} {i : ℕ} (f : F) {s : F ⊗[k] F} (hs : s ∈ w684590 D i) : f • s ∈ w684590 D i :=
  w069638.2 fun j hj => by rw [w084661, w069638.1 hs j hj, mul_zero]

theorem w641473 (f : F) (s : F ⊗[k] F) : f • s = f ⊗ₜ[k] (1 : F) * s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => simp [smul_tmul']
  | add s t hs ht => rw [smul_add, mul_add, hs, ht]

theorem w580702 {U U' W W' : Submodule k F} {u u' : F} (h : ∀ f ∈ U, u * f ∈ W) (h' : ∀ f ∈ U', u' * f ∈ W')
    {s : F ⊗[k] F} (hs : s ∈ box U U') : u ⊗ₜ[k] u' * s ∈ box W W' := by
  refine w866021 (p := fun s => u ⊗ₜ[k] u' * s ∈ box W W') (fun f hf q hq => ?_) (fun s t hs ht => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact w343672 (h f hf) (h' q hq)
  · rw [mul_add]
    exact Submodule.add_mem _ hs ht

theorem w358816 {U U' W : Submodule k F} {u : F} (h : ∀ f ∈ U, u * f ∈ W) {s : F ⊗[k] F} (hs : s ∈ box U U') :
    u • s ∈ box W U' := by
  rw [w641473]
  exact w580702 h (fun f hf => by simpa using hf) hs

theorem w035175 {A A' B B' : Set F} {u u' : F} (h : ∀ f ∈ A, u * f ∈ B) (h' : ∀ f ∈ A', u' * f ∈ B')
    {s : F ⊗[k] F} (hs : s ∈ w903181 k A A') : u ⊗ₜ[k] u' * s ∈ w903181 k B B' := by
  refine w564769 (p := fun s => u ⊗ₜ[k] u' * s ∈ w903181 k B B') (fun f hf q hq => ?_) ?_ (fun s t hs ht => ?_)
    (fun s hs => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact w083360 (h f hf) (h' q hq)
  · simp
  · rw [mul_add]
    exact AddSubgroup.add_mem _ hs ht
  · rw [mul_neg]
    exact AddSubgroup.neg_mem _ hs

theorem w763942 (E E' : v211053 k F) : (E + E').v957260 = E.v957260 + E'.v957260 :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem w221478 (P : w877358 k F) (n : ℤ) : v211053.v957260 (Finsupp.single P n) = n := Finsupp.sum_single_index rfl

noncomputable def w456205 : v211053 k F →+ ℤ := AddMonoidHom.mk' v211053.v957260 w763942

theorem w097386 : v211053.v957260 (0 : v211053 k F) = 0 := map_zero (w456205 (k := k) (F := F))

theorem w354840 (E : v211053 k F) : (-E).v957260 = -E.v957260 := map_neg w456205 E

theorem w670036 (E E' : v211053 k F) : (E - E').v957260 = E.v957260 - E'.v957260 := map_sub w456205 E E'

theorem w706039 (n : ℤ) (E : v211053 k F) : (n • E).v957260 = n * E.v957260 := map_zsmul w456205 n E

theorem w086525 {P P' : w877358 k F} (h : P.R = P'.R) : P = P' := by
  cases P
  cases P'
  congr

theorem w004236 (D : Derivation k F F) : w076961 (0 : Derivation ℤ k k) (D.restrictScalars ℤ) := fun c => by
  simp

namespace v398232
variable {X : Frame k F} (Q : v398232 X)

theorem w457691 (u q : F) : Q.ι (u ⊗ₜ[k] q) = algebraMap Q.Φ Q.G (Q.i u) * Q.j q := rfl

theorem v731433 (f : F) (s : F ⊗[k] F) : Q.ι (f • s) = Q.i f • Q.ι s := by
  rw [w641473, map_mul, w457691, map_one, mul_one, Algebra.smul_def]

end v398232

end w439130.w902588.v878938
