module
public import P.M48164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w176952
open w883580 w357961 w357961.w080701 w903466

private def w615066 (Q m : ℕ) (p : ZMod Q × ZMod m) : ZMod m :=
  if Q / m * m ≤ p.1.val then p.2 else (p.1.val : ZMod m)

private theorem w402037 {Q m : ℕ} {a : ZMod Q} (z : ZMod m) (h : ¬ Q / m * m ≤ a.val) :
    w615066 Q m (a, z) = (a.val : ZMod m) := by
  simp [w615066, h]

private theorem v160488 (Q m : ℕ) [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q / m * m ≤ x.val).card = Q - Q / m * m := by
  rw [← Nat.card_Ico (Q / m * m) Q]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hn.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_cast_of_lt hn.2]
    exact hn.1

private theorem w291280 (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun x : ZMod Q => ¬ Q / m * m ≤ x.val ∧ (x.val : ZMod m) = c).card = Q / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have w815056 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hc : ((Finset.range (Q / m * m)).filter fun n => n ≡ c.val [MOD m]).card = Q / m := by
    have h0 := Nat.count_modEq_card (Q / m * m) hm c.val
    rw [Nat.count_eq_card_filter_range] at h0
    rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
    simp
  refine Eq.trans ?_ hc
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hnq : n < Q := lt_of_lt_of_le hn.1 w815056
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hnq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, ZMod.val_cast_of_lt hnq]
    exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩

private theorem w027628 (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun p : ZMod Q × ZMod m => w615066 Q m p = c).card = Q := by
  classical
  have w815056 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have w660186 : ∀ a : ZMod Q, (∑ z : ZMod m, if w615066 Q m (a, z) = c then 1 else 0) =
      (if Q / m * m ≤ a.val then 1 else 0) +
        m * (if ¬ Q / m * m ≤ a.val ∧ (a.val : ZMod m) = c then 1 else 0) := by
    intro a
    by_cases hb : Q / m * m ≤ a.val
    · simp [w615066, hb]
    · by_cases hc : (a.val : ZMod m) = c
      · simp [w615066, hb, hc, ZMod.card]
      · simp [w615066, hb]
  simp_rw [w660186]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, v160488,
    w291280 Q m c]
  rw [Nat.mul_comm m (Q / m)]
  omega

private theorem w927400 (Q m : ℕ) [NeZero Q] [NeZero m] : v527728 (w615066 Q m) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, w027628, Fintype.card_prod, ZMod.card,
    ZMod.card]

private theorem w407776 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : v527728 f) (hg : v527728 g) : v527728 (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring

private theorem w161426 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, v527728 (f α)) :
    v527728 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

open w357961.w080701.w063112 in
private theorem w258259 {Q m : ℕ} [NeZero Q] [NeZero m] {V : w131897 → ZMod Q} (hV : w369767 V) :
    v780494 (fun o => Q / m * m ≤ (V o).val) ≤ (m : ℝ) / Q := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have w815056 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hrm : Q - Q / m * m < m := by
    have h1 : m * (Q / m) + Q % m = Q := Nat.div_add_mod Q m
    have h2 : Q % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  rw [w134808 hV (fun x : ZMod Q => Q / m * m ≤ x.val), w932335.v780494, ZMod.card]
  have hc := v160488 Q m
  calc _ = ((Q - Q / m * m : ℕ) : ℝ) / Q := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / Q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
        exact_mod_cast hrm.le

open w357961.w080701.w063112 in
private theorem w369835 {Q m : ℕ} [NeZero Q] [NeZero m] {V : w131897 → ZMod Q} (hV : w369767 V) (Z : w131897 → ZMod m) :
    v780494 (fun o => w615066 Q m (V o, Z o) ≠ w398963 m (fun o' => ((V o').val : ℤ)) o) ≤ (m : ℝ) / Q := by
  have hsub : {o | w615066 Q m (V o, Z o) ≠ w398963 m (fun o' => ((V o').val : ℤ)) o} ⊆
      {o | Q / m * m ≤ (V o).val} := by
    intro o ho
    by_contra hb
    apply ho
    rw [w402037 _ hb]
    simp [w398963]
  calc v780494 (fun o => w615066 Q m (V o, Z o) ≠ w398963 m (fun o' => ((V o').val : ℤ)) o)
      = w682678.real {o | w615066 Q m (V o, Z o) ≠ w398963 m (fun o' => ((V o').val : ℤ)) o} := rfl
    _ ≤ w682678.real {o | Q / m * m ≤ (V o).val} := measureReal_mono hsub
    _ ≤ (m : ℝ) / Q := w258259 hV

private theorem w043525 (Q : ℕ) [NeZero Q] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => Q - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective Q (by omega)
    _ = x := Finset.card_range x

private theorem w124314 (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
  have w102701 : Finset.univ.image (fun x : ZMod q => x.val) = Finset.range q := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ZMod.val_lt x
    · intro h
      exact ⟨(n : ZMod q), ZMod.val_cast_of_lt h⟩
  have hs : (∑ x : ZMod q, x.val) = ∑ n ∈ Finset.range q, n := by
    rw [← w102701, Finset.sum_image fun a _ b _ h => ZMod.val_injective q h]
  rw [hs, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left q (Nat.sub_le q 1)

open w357961.w080701.w063112 in
private theorem w664886 {Q q : ℕ} [NeZero Q] [NeZero q] {V : w131897 → ZMod Q × ZMod q} (hV : w369767 V) :
    v780494 (fun o => Q ≤ (V o).1.val + (V o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  classical
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card * 2 ≤ q * q := by
    have hsplit : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card =
        ∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc (∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card) * 2
        ≤ (∑ x : ZMod q, x.val) * 2 :=
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => w043525 Q x.val)
      _ ≤ q * q := w124314 q
  rw [w134808 hV (fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val), w932335.v780494, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hc : ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast hcard
  calc _ = ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) /
        ((Q : ℝ) * q) := by
        congr 1
        · congr 1
          convert rfl
        · push_cast; ring
    _ ≤ (q : ℝ) / (2 * Q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem v945318 {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem w509506 (m : ℕ) [NeZero m] {A : w131897 → ∀ α, ZMod (Q α)} {X : w131897 → ∀ α, ZMod (q α)}
    (h : w369767 fun o => (A o, X o)) :
    w369767 (fun o => w961946 (A o) (X o)) ∧ ∃ w849025 w870515 : w131897 → σ → ZMod m, w369767 (fun o => (w849025 o, w870515 o)) ∧
      (∀ α, v780494 (fun o => w849025 o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, v780494 (fun o => w870515 o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      ∀ α, v780494 (fun o => w849025 o α + w870515 o α ≠ w398963 m (fun o' => ((w961946 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) := by
  classical
  obtain ⟨hA, hX, w611673⟩ := w250976.1 h
  refine ⟨?_, ?_⟩
  · let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (w961946 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [w961946]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [w961946]) rfl }
    have h2 : w369767 (v908891 (fun o => w961946 (A o) (X o)) X) := w063112.w523873 h e
    exact w063112.w812984 h2
  · obtain ⟨Z, w512847, w467185⟩ := w264918 ((σ → ZMod m) × (σ → ZMod m)) h.1
    let w849025 : w131897 → σ → ZMod m := fun o α => w615066 (Q α) m (A o α, (Z o).1 α)
    let w870515 : w131897 → σ → ZMod m := fun o α => w615066 (q α) m (X o α, (Z o).2 α)
    have hW : w369767 (v908891 (fun o => (A o, X o)) Z) := w250976.2 ⟨h, w512847, w467185.symm⟩
    let e : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) × ((σ → ZMod m) × (σ → ZMod m)) ≃
        (∀ α, ZMod (Q α) × ZMod m) × (∀ α, ZMod (q α) × ZMod m) :=
      { toFun := fun p => ((fun α => (p.1.1 α, p.2.1 α)), fun α => (p.1.2 α, p.2.2 α))
        invFun := fun r => (((fun α => (r.1 α).1), fun α => (r.2 α).1),
          ((fun α => (r.1 α).2), fun α => (r.2 α).2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hV := w063112.w523873 hW e
    have hB : v527728 (Prod.map (fun (x : ∀ α, ZMod (Q α) × ZMod m) α => w615066 (Q α) m (x α))
        (fun (x : ∀ α, ZMod (q α) × ZMod m) α => w615066 (q α) m (x α))) :=
      w407776 (w161426 fun α => w927400 (Q α) m)
        (w161426 fun α => w927400 (q α) m)
    have hE : w369767 (fun o => (w849025 o, w870515 o)) := hV.comp hB
    have w238798 : ∀ α, w369767 fun o => A o α := ((w834876 (E := fun α o => A o α)).1 hA).1
    have w111153 : ∀ α, w369767 fun o => X o α := ((w834876 (E := fun α o => X o α)).1 hX).1
    have w129952 : ∀ α, v780494 (fun o => w849025 o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α :=
      fun α => w369835 (V := fun o => A o α) (w238798 α) (fun o => (Z o).1 α)
    have w669738 : ∀ α, v780494 (fun o => w870515 o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α :=
      fun α => w369835 (V := fun o => X o α) (w111153 α) (fun o => (Z o).2 α)
    refine ⟨w849025, w870515, hE, w129952, w669738, fun α => ?_⟩
    have w418712 : Indep (fun o => A o α) (fun o => X o α) :=
      w611673.mono (w063112.w733382 A fun a => a α) (w063112.w733382 X fun x => x α)
    have hP : w369767 (v908891 (fun o => A o α) (fun o => X o α)) := w250976.2 ⟨w238798 α, w111153 α, w418712⟩
    have hsub : {o | w849025 o α + w870515 o α ≠ w398963 m (fun o' => ((w961946 (A o') (X o') α).val : ℤ)) o} ⊆
        ({o | w849025 o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | w870515 o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val} := by
      intro o ho
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply ho
      rw [h1, h2]
      simp only [w398963, w961946]
      rw [v945318 _ _ h3]
      push_cast
      rfl
    calc v780494 (fun o => w849025 o α + w870515 o α ≠ w398963 m (fun o' => ((w961946 (A o') (X o') α).val : ℤ)) o)
        = w682678.real {o | w849025 o α + w870515 o α ≠ w398963 m (fun o' => ((w961946 (A o') (X o') α).val : ℤ)) o} := rfl
      _ ≤ w682678.real (({o | w849025 o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | w870515 o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val}) := measureReal_mono hsub
      _ ≤ w682678.real ({o | w849025 o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | w870515 o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o}) +
          w682678.real {o | Q α ≤ (A o α).val + (X o α).val} := measureReal_union_le _ _
      _ ≤ w682678.real {o | w849025 o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o} +
          w682678.real {o | w870515 o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o} +
          w682678.real {o | Q α ≤ (A o α).val + (X o α).val} := by
        gcongr
        exact measureReal_union_le _ _
      _ ≤ (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) :=
        add_le_add (add_le_add (w129952 α) (w669738 α)) (w664886 hP)

end w920300.v359527.w176952
