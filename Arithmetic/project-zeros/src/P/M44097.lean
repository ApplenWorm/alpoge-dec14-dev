module
public import P.M58192
public import P.M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

theorem w431018 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  unfold w541013.v163401 w909024
  change ((((E.w.v072991 1).repr (w883580.Field.w136914 (E.w.v072991 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  unfold w883580.Field.w136914
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem w036030 (E : w541013 L) (r : ℕ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    r ≤ ⌈E.Z ^ 5⌉₊ - 2 * E.υ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  have w691213 : (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo := E.w654594.1.2.2.2.2.1
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) w874779
  have w206306 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (by nlinarith)) w691213
  have w460004 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
  have w094430 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w518418 : (1 : ℝ) ≤ Real.log (E.P : ℝ) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (by norm_num) w460004
    linarith
  have w974735 : ((E.P : ℝ)) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.w059964
  have w463900 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.log E.sc.lo := by
    have := Real.log_le_log (pow_pos w094430 _) w974735
    rw [Real.log_pow, Real.log_mul w094430.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at this
    push_cast at this
    linarith
  have hsq : Real.sqrt E.Z ≤ E.Z := by
    have s0 := Real.sqrt_nonneg E.Z
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ E.Z by linarith)
    nlinarith
  have hlo : Real.log E.sc.lo ≤ E.Z := le_trans E.w717163 hsq
  have w202142 : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
    by_contra hc
    push Not at hc
    have w633175 : (1 : ℝ) ≤ E.υ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 w633175) (sub_nonneg.2 w518418)]
  have w934531 : E.Z ≤ E.Z ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < E.Z by linarith) 2]
  have w736493 : 3 * E.Z ^ 3 ≤ E.Z ^ 5 := by
    have h2 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    calc 3 * E.Z ^ 3 = E.Z ^ 3 * 3 := by ring
      _ ≤ E.Z ^ 3 * E.Z ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E.Z ^ 5 := by ring
  have hsum : (r : ℝ) + 2 * E.υ ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := by
    have := Nat.le_ceil (E.Z ^ 5)
    nlinarith
  have w401818 : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast hsum
  omega

theorem w616120 (κ : ℕ) (E : w541013 L) (h : E.v364617 (κ + 2)) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  obtain ⟨hc, hZT, -⟩ := h
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w665466 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
  have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  have w691213 : (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo := E.w654594.1.2.2.2.2.1
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) w874779
  have w813904 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) w691213
  have w206306 : 1 ≤ E.sc.lo := by nlinarith
  have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    unfold w541013.Υ
    push_cast
    exact this
  have w907708 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have w667311 : E.sc.lo ≤ E.sc.lo ^ 2 := by nlinarith
    have w747623 : 1 ≤ (E.Υ : ℝ) := by linarith
    have : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    linarith
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.w982104) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have w180398 : 0 < E.Z ^ κ := pow_pos (by linarith) _
  have w951511 : E.sc.T ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have w814361 : 0 < E.g.β := by linarith
    have : E.g.β⁻¹ * (E.g.β * E.sc.T) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul w665466 (le_trans w813904 w907708) (by nlinarith) (by linarith [inv_pos.2 w814361])
    rwa [← mul_assoc, inv_mul_cancel₀ w814361.ne', one_mul] at this
  have w371036 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ w371036 (by positivity)]
  have w739492 : E.Z ^ (κ + 2) = E.Z ^ κ * E.Z * E.Z := by ring
  have : (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z ^ (κ + 2) := by
    rw [w739492]
    have h32 : (32 : ℝ) * E.Z ^ κ ≤ E.Z * E.Z ^ κ := mul_le_mul_of_nonneg_right (by linarith) w180398.le
    calc (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z * (32 * E.Z ^ κ) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ E.Z * (E.Z * E.Z ^ κ) := mul_le_mul_of_nonneg_left h32 (by linarith)
      _ = E.Z ^ κ * E.Z * E.Z := by ring
  linarith

theorem w559204 {ι D Δ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype Δ] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, Γ i → Δ) (hf : ∀ i, v527728 (f i)) :
    v527728 (fun (a : ∀ i, D → Γ i) (i : ι) (j : D) => f i (a i j)) := by
  classical
  intro c
  let e : {a : ∀ i, D → Γ i // (fun i j => f i (a i j)) = c} ≃ ∀ i (j : D), {g : Γ i // f i g = c i j} :=
    { toFun := fun a i j => ⟨a.1 i j, congrFun (congrFun a.2 i) j⟩
      invFun := fun b => ⟨fun i j => (b i j).1, funext fun i => funext fun j => (b i j).2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun b => funext fun i => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_pi, Fintype.card_pi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hf i (c i j)

def w636550 (m q : ℕ) (x : ZMod q) (v : ZMod m) : ZMod m :=
  if x.val < m * (q / m) then ((x.val : ℕ) : ZMod m) else v

theorem w989433 {m Q y b : ℕ} (hy : y < m * Q) (hb : b < m) : m * (y / m) + b < m * Q := by
  have h1 : y / m < Q := Nat.div_lt_of_lt_mul hy
  have h2 : m * (y / m + 1) ≤ m * Q := Nat.mul_le_mul_left m h1
  rw [Nat.mul_succ] at h2
  omega

theorem w867707 (m q M : ℕ) [NeZero m] [NeZero q] [NeZero M] :
    v527728 (fun p : ZMod q × (ZMod m × ZMod M) => (w636550 m q p.1 p.2.1, p.2.2)) := by
  classical
  rintro ⟨a, b⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : m * (q / m) ≤ q := Nat.mul_div_le q m
  have ha : a.val < m := ZMod.val_lt a
  let e : {p : ZMod q × (ZMod m × ZMod M) // (w636550 m q p.1 p.2.1, p.2.2) = (a, b)} ≃ ZMod q :=
    { toFun := fun p => if p.1.1.val < m * (q / m) then ((m * (p.1.1.val / m) + p.1.2.1.val : ℕ) : ZMod q) else p.1.1
      invFun := fun y => if hy : y.val < m * (q / m) then
          ⟨(((m * (y.val / m) + a.val : ℕ) : ZMod q), (((y.val : ℕ) : ZMod m), b)), by
            have hlt := w989433 hy ha
            have w107972 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
            simp only [w636550, w107972, hlt, ite_true, Prod.mk.injEq, and_true]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]⟩
        else ⟨(y, (a, b)), by simp [w636550, hy]⟩
      left_inv := by
        rintro ⟨⟨x, v, b'⟩, hp⟩
        simp only [Prod.mk.injEq] at hp
        obtain ⟨hR, rfl⟩ := hp
        by_cases hx : x.val < m * (q / m)
        · have w573381 : v.val < m := ZMod.val_lt v
          have hlt := w989433 hx w573381
          have w107972 : ((m * (x.val / m) + v.val : ℕ) : ZMod q).val = m * (x.val / m) + v.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have w157548 : (m * (x.val / m) + v.val) / m = x.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt w573381, add_zero]
          have w245098 : (m * (x.val / m) + v.val) % m = v.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt w573381]
          simp only [w636550, hx, ite_true] at hR
          simp only [hx, ite_true, w107972, hlt, dite_true, w157548]
          apply Subtype.ext
          simp only [Prod.mk.injEq]
          refine ⟨?_, ?_, trivial⟩
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (w989433 hx ha) hqm), ← hR,
              ZMod.val_natCast]
            exact Nat.div_add_mod x.val m
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, w245098]
        · simp only [w636550, hx, ite_false] at hR
          subst hR
          simp [hx]
      right_inv := by
        intro y
        by_cases hy : y.val < m * (q / m)
        · have hlt := w989433 hy ha
          have w107972 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have w157548 : (m * (y.val / m) + a.val) / m = y.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]
          simp only [hy, dite_true, w107972, hlt, ite_true, w157548]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.div_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt y)]
        · simp [hy] }
  rw [Nat.card_congr e, Nat.card_zmod]
  simp [Fintype.card_prod, ZMod.card]

theorem w088853 {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (m N : ℕ) [NeZero m] [NeZero N] (hmN : m ∣ N) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, w131897 → w778835 D (q i)) (hX : w369767 fun o i => X i o) :
    ∃ w136728 : ι → w131897 → w778835 D N, w369767 (fun o i => w136728 i o) ∧
      ∀ i, v780494 (fun o => ∃ j, (((w136728 i o j).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
        Fintype.card D * m / q i := by
  classical
  obtain ⟨M, rfl⟩ := hmN
  have : NeZero M := ⟨fun h => NeZero.ne (m * M) (by rw [h, mul_zero])⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nonempty (ι → D → ZMod m × ZMod M) := ⟨fun _ _ => (0, 0)⟩
  obtain ⟨V, hV, hind⟩ := w357961.w080701.w264918 (ι → D → ZMod m × ZMod M) hX.1
  have w286148 : w369767 (v908891 (fun o i => X i o) V) := w250976.2 ⟨hX, hV, hind.symm⟩
  let e : (∀ i, w778835 D (q i)) × (ι → D → ZMod m × ZMod M) ≃ ∀ i, D → ZMod (q i) × (ZMod m × ZMod M) :=
    { toFun := fun p i j => (p.1 i j, p.2 i j)
      invFun := fun b => (fun i j => (b i j).1, fun i j => (b i j).2)
      left_inv := fun p => rfl
      right_inv := fun b => rfl }
  have w721042 : w369767 (fun o => e (v908891 (fun o i => X i o) V o)) := w063112.w523873 w286148 e
  have w315701 := w721042.comp (w559204 (D := D)
    (fun i (p : ZMod (q i) × (ZMod m × ZMod M)) => (w636550 m (q i) p.1 p.2.1, p.2.2))
    (fun i => w867707 m (q i) M))
  let w382967 : (ι → D → ZMod m × ZMod M) ≃ (ι × D → ZMod m) × (ι × D → ZMod M) :=
    { toFun := fun y => (fun k => (y k.1 k.2).1, fun k => (y k.1 k.2).2)
      invFun := fun z i j => (z.1 (i, j), z.2 (i, j))
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have w015004 := w063112.w523873 w315701 w382967
  obtain ⟨hR, w208019⟩ := w920300.v476373.w815037 (D := ι × D) (k := m) (M := M)
    (fun o k => w636550 m (q k.1) (X k.1 o k.2) (V o k.1 k.2).1) (fun o k => (V o k.1 k.2).2) w015004
  refine ⟨fun i o j => (((w636550 m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
    ZMod (m * M)), w063112.w523873 hR (Equiv.curry ι D (ZMod (m * M))), fun i => ?_⟩
  have w751579 : 0 < q i := Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hsub : v780494 (fun o => ∃ j, (((((w636550 m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
      ZMod (m * M)).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
      v780494 (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    obtain ⟨j, hj⟩ := ho
    refine ⟨j, le_of_not_gt fun hlt => hj ?_⟩
    rw [w208019 o (i, j)]
    simp only [w636550, hlt, ite_true]
  have hunion : v780494 (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) ≤
      ∑ j : D, v780494 (fun o => m * (q i / m) ≤ (X i o j).val) := by
    unfold w357961.w080701.v780494
    have w181343 : {ω : w131897 | ∃ j, m * (q i / m) ≤ (X i ω j).val} = ⋃ j, {ω : w131897 | m * (q i / m) ≤ (X i ω j).val} := by
      ext ω
      simp
    rw [w181343]
    exact measureReal_iUnion_fintype_le _
  have w598021 : w369767 (X i) := (w834876.1 hX).1 i
  have w313712 : ∀ j : D, v780494 (fun o => m * (q i / m) ≤ (X i o j).val) ≤ (m : ℝ) / q i := by
    intro j
    have w404303 := w598021.comp (w904530 (Pi.evalAddMonoidHom (fun _ : D => ZMod (q i)) j)
      (fun z => ⟨fun _ => z, rfl⟩))
    have hj : v780494 (fun o => m * (q i / m) ≤ (X i o j).val) =
        w932335.v780494 (fun z : ZMod (q i) => m * (q i / m) ≤ z.val) :=
      w063112.w134808 w404303 (fun z : ZMod (q i) => m * (q i / m) ≤ z.val)
    rw [hj]
    unfold w932335.v780494
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤
        (Finset.Ico (m * (q i / m)) (q i)).card := by
      apply Finset.card_le_card_of_injOn ZMod.val
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hz, ZMod.val_lt z⟩
      · exact (ZMod.val_injective _).injOn
    rw [Nat.card_Ico] at hc
    have h1 := Nat.mod_add_div (q i) m
    have h2 := Nat.mod_lt (q i) hm
    have h3 : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤ m := by omega
    convert (Nat.cast_le (α := ℝ)).2 h3 using 3
    ext z
    simp
  calc _ ≤ _ := hsub
    _ ≤ _ := hunion
    _ ≤ ∑ _j : D, (m : ℝ) / q i := Finset.sum_le_sum fun j _ => w313712 j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem w945056 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q q' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (W : ∀ i, w131897 → w778835 E.w.D (q' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) → E.w295295 X →
      E.w295295 W →
      ∃ (w136728 : ι → w131897 → w778835 E.w.D (w973883 E 2)) (D : ι → w131897 → w778835 E.w.D (w973883 E 3))
        (H : ι → w131897 → w778835 E.w.D (E.w430760 r)),
        E.w295295 w136728 ∧ (∀ i, v780494 (fun ω => E.v163401 r (w136728 i) ω ≠ E.v163401 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) ∧
        E.w295295 D ∧ w369767 (fun ω => ((fun i => w136728 i ω), (fun i => D i ω))) ∧
        w369767 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        w369767 (fun ω => ((fun i => w136728 i ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
        w357961.w080701.Indep (fun ω => ((fun i => w136728 i ω), (fun i => W i ω))) (fun ω i => D i ω) := by
  intro κ
  refine ⟨κ + 2, fun E hE ι _ _ r q q' _ _ X W _ hr hq hX hW => ?_⟩
  have w895930 : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ w973883 E 2 := pow_dvd_pow _ (w036030 E r hr)
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have w280692 : 0 < E.Υ ^ 2 := by
    show 0 < (E.P ^ E.υ) ^ 2
    exact pow_pos (pow_pos hP0 _) 2
  obtain ⟨w136728, w393951, w535100⟩ := w088853 (E.P ^ r) (w973883 E 2) hdvd q X hX
  obtain ⟨w774279, hI1⟩ := w393951.1
  obtain ⟨w932084, hI2⟩ := hW.1
  have w286148 : DependsOn (fun ω => ((fun i => w136728 i ω), (fun i => W i ω))) ((w774279 ∪ w932084 : Finset v642603) : Set v642603) :=
    fun x y h => Prod.ext (hI1 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))))
      (hI2 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))))
  have w660390 : DependsOn (fun ω i => w136728 i ω) ((w774279 ∪ w932084 : Finset v642603) : Set v642603) :=
    fun x y h => congrArg Prod.fst (w286148 h)
  obtain ⟨w286322, J, hIJ, w795290, w841417⟩ :=
    w357961.w080701.w945056 ((ι → w778835 E.w.D (w973883 E 3)) × (ι → w778835 E.w.D (E.w430760 r))) (w774279 ∪ w932084)
  have w136467 : DependsOn w286322 (J : Set v642603) := w063112.w963161 w841417
  have w296089 : DependsOn (fun ω i => (w286322 ω).1 i) (J : Set v642603) := fun x y h => congrArg Prod.fst (w136467 h)
  have w035769 : w369767 (v908891 (fun ω i => (w286322 ω).1 i) (fun ω i => (w286322 ω).2 i)) := w795290
  have w575570 : w369767 (fun ω i => (w286322 ω).1 i) := (w250976.1 w035769).1
  refine ⟨w136728, fun i ω => (w286322 ω).1 i, fun i ω => (w286322 ω).2 i, w393951, fun i => ?_, w575570,
    w250976.2 ⟨w393951, w575570, w188743 w660390 w296089 hIJ⟩, w035769,
    w250976.2 ⟨w393951, w035769, w188743 w660390 w136467 hIJ⟩, w188743 w286148 w296089 hIJ⟩
  have hsub : v780494 (fun ω => E.v163401 r (w136728 i) ω ≠ E.v163401 r (X i) ω) ≤
      v780494 (fun o => ∃ j, (((w136728 i o j).val : ℕ) : ZMod (E.P ^ r)) ≠ (((X i o j).val : ℕ) : ZMod (E.P ^ r))) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    by_contra hn
    push Not at hn
    exact ho (funext fun j => by rw [w431018, w431018]; exact hn j)
  have w751579 : (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast hq i
  have w480655 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
  have w371036 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast w280692
  have w157548 : (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ w480655 w371036]
    push_cast
    have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left w751579 w579870]
  calc _ ≤ _ := hsub
    _ ≤ _ := w535100 i
    _ ≤ _ := w157548
    _ ≤ _ := w616120 κ E hE

end w621177

end w920300.w541013

end
