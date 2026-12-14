module
public import P.M95510

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace w540589

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

def w615066 (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

def w152302 (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
theorem w622487 (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
theorem w159974 (c : ZMod m × Fin (q / m)) : (w152302 c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold w152302
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((w622487 c).trans_le (Nat.div_mul_le_self q m))]

theorem w969994 {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = w152302 c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [w159974, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have w573381 := w159974 (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [w573381, ZMod.val_natCast, e1]
    · simp only [w573381, e2]

omit [NeZero m] in
theorem w291280 : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
theorem w405664 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [w291280, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

theorem w597778 (c : ZMod m × Fin (q / m)) : Fintype.card {p // w615066 p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if w615066 (x, u) = c then 1 else 0) =
      (if x = w152302 c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), w615066 (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [w615066, h]
      simp only [hx, w969994 h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have w713276 : x ≠ w152302 c := by
        rintro rfl; exact h (by rw [w159974]; exact w622487 c)
      have hx : ∀ u : ZMod m × Fin (q / m), w615066 (x, u) = u := fun u => by simp [w615066, h]
      simp [hx, w713276, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, w405664, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

def w489542 {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => w615066 (p.1 α, p.2 α)

theorem w490092 {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    v527728 (w489542 (q := q) (m := m)) := by
  intro c
  let e : {p // w489542 (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // w615066 r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, w597778, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]

theorem w407776 {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : v527728 f) : v527728 (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, h⟩ := p
        have h2 : y' = y := congrArg Prod.snd h
        subst h2
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem w629830 {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    {x : ZMod (p ^ n)} (hx : ¬ IsUnit x) : ZMod.castHom (dvd_pow_self p hn) (ZMod p) x = 0 := by
  have hpn : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hdvd : p ∣ x.val := by
    by_contra hnd
    apply hx
    have hc : x.val.Coprime (p ^ n) :=
      (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hn) _ _).2
        (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd))
    have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 hc
    rwa [ZMod.natCast_zmod_val] at this
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd

theorem w084876 {R : Type} [CommRing R] [Nontrivial R] {D : Type} [Fintype D]
    (b : Module.Basis D ℤ R) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (φ : R →+* ZMod (p ^ n)) :
    ∃ j, IsUnit (φ (b j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ := b.index_nonempty
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact ⟨j, isUnit_of_subsingleton _⟩
  · by_contra h
    simp only [not_exists] at h
    have h1 : (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)).comp φ 1 = 0 := by
      rw [← b.sum_repr 1, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_zsmul, RingHom.comp_apply, w629830 hn.ne' (h j), _root_.smul_zero]
    rw [map_one] at h1
    exact one_ne_zero h1

def w433116 {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} (r : D → ZMod m) (j : D)
    (y : {c // c ≠ j} → ZMod q) : ZMod m :=
  ∑ c : {c // c ≠ j}, ((y c).val : ZMod m) * r c.1

def w182845 {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} [NeZero m] [NeZero q] (r : D → ZMod m) (j : D)
    (u : (ZMod m)ˣ) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) : D → ZMod q :=
  fun c => if h : c = j then w152302 ((p.1 - w433116 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), p.2.1) else p.2.2 ⟨c, h⟩

section w070497
variable {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} [NeZero m] [NeZero q] (r : D → ZMod m) (j : D)
  (u : (ZMod m)ˣ)

theorem w647709 (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    w182845 r j u p j = w152302 ((p.1 - w433116 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), p.2.1) := by
  simp [w182845]

theorem w319943 (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) (c : {c // c ≠ j}) :
    w182845 r j u p c.1 = p.2.2 c := by
  simp [w182845, c.2]

theorem w202938 (hj : r j = u) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    ∑ c, ((w182845 r j u p c).val : ZMod m) * r c = p.1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, w647709]
  simp only [w319943, w159974, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val, hj]
  change (p.1 - w433116 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) + w433116 r j p.2.2 = p.1
  rw [mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]

theorem w385302 (hj : r j = u) : Function.Injective (w182845 (q := q) r j u) := by
  intro p p' h
  have h1 : p.1 = p'.1 := by rw [← w202938 r j u hj p, ← w202938 r j u hj p', h]
  have h3 : p.2.2 = p'.2.2 := by
    funext c
    have := congrFun h c.1
    rwa [w319943, w319943] at this
  have h2 : p.2.1 = p'.2.1 := by
    have hj' := congrFun h j
    rw [w647709, w647709, h1, h3] at hj'
    have w573381 := congrArg ZMod.val hj'
    rw [w159974, w159974] at w573381
    dsimp only at w573381
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (by omega)
  exact Prod.ext h1 (Prod.ext h2 h3)

end w070497

theorem w293879 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {P : Nat.Primes}
    (hP : P ∈ w.w467740) (n : ℕ) (b : Module.Basis w.D ℤ (𝓞 L)) {q : ℕ} (x : w778835 w.D q) :
    w.w293067 P n (w136914 b x) = ∑ c, ((x c).val : ZMod ((P : ℕ) ^ n)) * w.w834790 P hP n (b c) := by
  unfold w136914
  unfold w178017.w293067
  rw [dite_cond_eq_true (eq_true hP)]
  show (w.w834790 P hP n) (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  simp only [zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast]

theorem w528022 {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} [NeZero m] (r : D → ZMod m) (j : D)
    (u : (ZMod m)ˣ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → w131897 → (D → ZMod (q α))}
    (hX : w369767 fun o α => X α o) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z) (hXZ : Indep (fun o α => X α o) Z)
    (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → w131897 → ZMod m) (Q : (α : σ) → w131897 → Fin (q α / m) × ({c // c ≠ j} → ZMod (q α))),
      w369767 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, v780494 (fun o => X α o ≠ w182845 r j u (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨w673151, hIX⟩ := hX.1
  obtain ⟨w809988, w094024⟩ := w512847
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, w513829, hU, w171588⟩ := w945056 ((α : σ) → ZMod m × Fin (q α / m)) (w673151 ∪ w809988)
  have w563258 := w063112.w963161 w171588
  have w651203 : Indep (fun o α => X α o) U :=
    w188743 hIX w563258 (Finset.disjoint_of_subset_left Finset.subset_union_left w513829)
  have w873781 : Indep U (v908891 (fun o α => X α o) Z) :=
    w188743 w563258 (w063112.w020749 hIX w094024) w513829.symm
  have w650097 : Indep (v908891 U (fun o α => X α o)) Z := (Indep.v084743 w873781 hXZ).1
  let e1 : ((α : σ) → D → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m)) ≃
      (((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) × ((α : σ) → {c // c ≠ j} → ZMod (q α)) :=
    { toFun := fun p => ((fun α => p.1 α j, p.2), fun α c => p.1 α c.1)
      invFun := fun p => (fun α c => if h : c = j then p.1.1 α else p.2 α ⟨c, h⟩, p.1.2)
      left_inv := fun p => Prod.ext (funext fun α => funext fun c => by by_cases h : c = j <;> simp [h]) rfl
      right_inv := fun p => Prod.ext (Prod.ext (funext fun α => by simp) rfl)
        (funext fun α => funext fun c => by simp [c.2]) }
  let e2 : ((α : σ) → ZMod m × Fin (q α / m)) × ((α : σ) → {c // c ≠ j} → ZMod (q α)) ≃
      ((α : σ) → ZMod m × (Fin (q α / m) × ({c // c ≠ j} → ZMod (q α)))) :=
    { toFun := fun p α => ((p.1 α).1 * (u : ZMod m) + w433116 r j (p.2 α), ((p.1 α).2, p.2 α))
      invFun := fun p => (fun α => (((p α).1 - w433116 r j (p α).2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), (p α).2.1), fun α => (p α).2.2)
      left_inv := fun p => Prod.ext (funext fun α => Prod.ext (by simp) rfl) rfl
      right_inv := fun p => funext fun α => Prod.ext (by simp) rfl }
  have h0 : w369767 (v908891 (fun o α => X α o) U) := w250976.2 ⟨hX, hU, w651203⟩
  have h1 := w063112.w523873 h0 e1
  have h2 := h1.comp (w407776 (Y := (α : σ) → {c // c ≠ j} → ZMod (q α)) (w490092 (q := q) (m := m)))
  have h3 := w063112.w523873 h2 e2
  obtain ⟨E, hE⟩ : ∃ E : σ → w131897 → ZMod m,
      E = fun α o => (w489542 ((fun α => X α o j), U o) α).1 * (u : ZMod m) + w433116 r j (fun c => X α o c.1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (α : σ) → w131897 → Fin (q α / m) × ({c // c ≠ j} → ZMod (q α)),
      Q = fun α o => ((w489542 ((fun α => X α o j), U o) α).2, fun c => X α o c.1) := ⟨_, rfl⟩
  refine ⟨E, Q, ?_, ?_, ?_⟩
  · rw [hE, hQ]
    exact h3
  · refine w650097.mono ?_ (w063112.w656511 Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    have h3 : ∀ α, X α o = X α o' := fun α => congrFun h2 α
    simp only [hE, hQ, h1, h3]
  · intro α
    have hsub : {o | X α o ≠ w182845 r j u (E α o, Q α o)} ⊆ {o | ¬ (X α o j).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : w489542 ((fun α => X α o j), U o) α =
          (((X α o j).val : ZMod m), ⟨(X α o j).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [w489542, w615066, hlt]
      funext c
      by_cases hc : c = j
      · rw [hc, w647709]
        simp only [hE, hQ, he, add_sub_cancel_right, Units.mul_inv_cancel_right]
        exact (w969994 hlt _).1 rfl
      · rw [w319943 r j u (E α o, Q α o) ⟨c, hc⟩]
        simp only [hQ]
    have w093696 : w369767 (X α) := (w834876.1 hX).1 α
    have w404303 : w369767 (fun o => X α o j) :=
      w093696.comp (w904530 (Pi.evalAddMonoidHom (fun _ : D => ZMod (q α)) j) fun y => ⟨fun _ => y, rfl⟩)
    calc v780494 (fun o => X α o ≠ w182845 r j u (E α o, Q α o))
        ≤ v780494 (fun o => ¬ (X α o j).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [w063112.w134808 w404303 (fun x => ¬ x.val < q α / m * m)]
        unfold w932335.v780494
        rw [ZMod.card]
        congr 2
        convert w405664 (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

end w540589

end w883580.Field.v690086
