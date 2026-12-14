module
public import P.M48164
public import P.M93660

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w142571
open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v359527
private def mk (N m : ℕ) (p : ZMod m × Fin (N / m) × ZMod N) : ZMod N :=
  if N / m * m ≤ p.2.2.val then p.2.2 else ((p.1.val + m * (p.2.1 : ℕ) : ℕ) : ZMod N)
private theorem w319272 {N m : ℕ} [NeZero m] (e : ZMod m) (t : Fin (N / m)) :
    e.val + m * (t : ℕ) < N / m * m := by
  have he := ZMod.val_lt e
  have ht := t.isLt
  calc e.val + m * (t : ℕ) < m + m * (t : ℕ) := Nat.add_lt_add_right he _
    _ = m * ((t : ℕ) + 1) := by ring
    _ ≤ m * (N / m) := Nat.mul_le_mul_left _ ht
    _ = N / m * m := Nat.mul_comm _ _
private theorem w756957 {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : (mk N m p).val = p.1.val + m * (p.2.1 : ℕ) := by
  simp only [mk, h, ↓reduceIte, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ((w319272 _ _).trans_le (Nat.div_mul_le_self N m))
private theorem w624242 (N m : ℕ) [NeZero N] :
    Fintype.card {v : ZMod N // ¬ N / m * m ≤ v.val} = N / m * m := by
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
  exact
    { toFun := fun v => ⟨v.1.val, by have := v.2; omega⟩
      invFun := fun i => ⟨(i.1 : ZMod N), by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)]; have := i.2; omega⟩
      left_inv := fun v => Subtype.ext (ZMod.natCast_zmod_val v.1)
      right_inv := fun i => Fin.ext (ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)) }
private theorem w833804 (N m : ℕ) [NeZero N] [NeZero m] : v527728 (mk N m) := by
  classical
  intro c
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  by_cases hc : N / m * m ≤ c.val
  · have e : {p // mk N m p = c} ≃ ZMod m × Fin (N / m) :=
      { toFun := fun p => (p.1.1, p.1.2.1)
        invFun := fun r => ⟨(r.1, r.2, c), by simp [mk, hc]⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have w573381 : v = c := by
            by_cases w573381 : N / m * m ≤ v.val
            · simpa [mk, w573381] using hp
            · exfalso
              have h1 := w756957 (p := (e, t, v)) w573381
              rw [hp] at h1
              have := w319272 (N := N) e t
              simp only at h1
              omega
          subst w573381
          rfl
        right_inv := fun r => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  · have w005232 : c.val < N / m * m := by omega
    have hm : 0 < m := Nat.pos_of_ne_zero   (NeZero.ne m)
    have w157548 : c.val / m < N / m := by
      rw [Nat.div_lt_iff_lt_mul hm]; exact  w005232
    have e : {p // mk N m p = c} ≃ {v :     ZMod N // ¬ N / m * m ≤ v.val} :=
      { toFun := fun p => ⟨p.1.2.2, by
          intro w573381
          have := p.2
          simp only [mk, w573381, ite_true] at this
          exact hc (this ▸ w573381)⟩
        invFun := fun v => ⟨(((c.val % m    : ℕ) : ZMod m), ⟨c.val / m, w157548⟩, v.1), by
          have h1 := w756957 (p := (((c.val % m : ℕ) : ZMod m), ⟨c.val / m, w157548⟩, v.1)) v.2
          apply ZMod.val_injective
          rw [h1]
          simp only [ZMod.val_natCast, Nat.mod_mod]
          exact Nat.mod_add_div _ _⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have w573381 : ¬ N / m * m ≤ v.val := by
            intro w573381
            simp only [mk, w573381, ite_true] at hp
            exact hc (hp ▸ w573381)
          have h1 := w756957 (p := (e,      t, v)) w573381
          rw [hp] at h1
          simp only at h1
          have he : e.val < m := ZMod.val_lt e
          have w245098 : c.val % m = e.val  := by
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
          have w672845 : c.val / m = (t : ℕ) := by
            rw [h1, Nat.add_mul_div_left    _ _ hm, Nat.div_eq_of_lt he, zero_add]
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext (Fin.ext w672845) rfl)
          show ((c.val % m : ℕ) : ZMod m)   = e
          rw [w245098, ZMod.natCast_zmod_val]
        right_inv := fun v => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, w624242]
    ring
private theorem w852239 {N m : ℕ} [NeZero N] [NeZero m] {V : w131897 → ZMod N} (hV : w369767 V) :
    v780494 (fun o => N / m * m ≤ (V o).val) ≤ (m : ℝ) / N := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hrm : N - N / m * m < m := by
    have h1 : m * (N / m) + N % m = N := Nat.div_add_mod N m
    have h2 : N % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  rw [w134808 hV (fun x : ZMod N => N / m * m ≤ x.val), w932335.v780494, ZMod.card]
  have hc : (Finset.univ.filter fun x : ZMod N => N / m * m ≤ x.val).card = N - N / m * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
      (fun x : ZMod N => N / m * m ≤ x.val)
    have h2 : (Finset.univ.filter fun x : ZMod N => ¬ N / m * m ≤ x.val).card = N / m * m := by
      have h3 := w624242 N m
      rw [Fintype.card_subtype] at h3
      exact h3
    rw [h2, Finset.card_univ, ZMod.card] at h1
    omega
  calc _ = ((N - N / m * m : ℕ) : ℝ) / N := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        exact_mod_cast hrm.le
private theorem w185075 (N : ℕ) [NeZero N] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => N - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective N (by omega)
    _ = x := Finset.card_range x
private theorem w019590 (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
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
private theorem w177404 {Q q : ℕ} [NeZero Q] [NeZero q] {V : w131897 → ZMod Q × ZMod q} (hV : w369767 V) :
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
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => w185075 Q x.val)
      _ ≤ q * q := w019590 q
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
private theorem w698715 {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]
private theorem w860205 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : v527728 f) (hg : v527728 g) : v527728 (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring
private theorem w612812 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, v527728 (f α)) :
    v527728 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)
private theorem w908958 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z)
    (f : ∀ α, Γ α → Δ α) : w380137 fun α o => f α (Z α o) := by
  classical
  obtain ⟨g, I, hd, w578199⟩ := h.w731748
  have h1 : w380137 fun α => w205776 g (fun o => f α (Z α o)) :=
    w902886 (fun α => w366782 (w578199 α) (w733382 _ _)) hd
  have hL : ∀ α, Loc fun o => f α (Z α o) := fun α => Loc.w966344 (h.1 α) (w733382 _ _)
  refine ⟨hL, fun c => ?_⟩
  have e := h1.2 c
  have hA : Loc fun o => ∀ α, f α (Z α o) = c α :=
    Loc.w966344 (Loc.v361912 h.1) fun o o' ho => by
      have : ∀ α, Z α o = Z α o' := fun α => congrFun ho α
      simp only [this]
  rw [show (fun ω => ∀ α, w205776 g (fun o => f α (Z α o)) ω = c α) =
      w205776 g (fun o => ∀ α, f α (Z α o) = c α) from rfl, w428642 g hA] at e
  rw [e]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hA' : Loc fun o => f α (Z α o) = c α := Loc.w966344 (hL α) fun o o' ho => by rw [ho]
  exact w428642 g hA'
private theorem w775159 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho
private theorem w812356 {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : ((((mk N m p).val : ℤ)) : ZMod m) = p.1 := by
  rw [w756957 h]
  push_cast
  simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
theorem w751975 (m : ℕ) [NeZero m] (w125084 : ∀ α, m ≤ q α) (w071167 : ∀ α, q α ≤ Q α) :
    ∃ (A : w131897 → ∀ α, ZMod (Q α)) (X : w131897 → ∀ α, ZMod (q α)) (w849025 w870515 : w131897 → σ → ZMod m)
      (T : w131897 → ∀ α, Fin (q α / m)),
      w369767 (fun o => (A o, X o)) ∧ w369767 (fun o => (w849025 o, w870515 o)) ∧
      (∀ α, v780494 (fun o => w849025 o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, v780494 (fun o => w870515 o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      (∀ α, v780494 (fun o => w849025 o α + w870515 o α ≠ w398963 m (fun o' => ((w961946 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α)) ∧
      Indep (fun o => (w849025 o, w870515 o)) T ∧ w369767 (v908891 w870515 T) ∧
      w380137 (fun α => v908891 (fun o => X o α) (v908891 (fun o => w870515 o α) (fun o => T o α))) ∧
      ∀ α, v780494 (fun o => w136914 (fun o => X o α) o ≠ w136914 (fun o => w870515 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
        (m : ℝ) / q α := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : ∀ α, NeZero (Q α / m) := fun α => ⟨(Nat.div_pos ((w125084 α).trans (w071167 α)) hm0).ne'⟩
  have : ∀ α, NeZero (q α / m) := fun α => ⟨(Nat.div_pos (w125084 α) hm0).ne'⟩
  obtain ⟨W, hW, -⟩ := w264918
    (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α)))
    (Z := fun _ : w131897 => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨w841485, w143720⟩ := (w834876 (E := fun α o => W o α)).1 hW
  have w611673 : w369767 (fun o => ((fun α => mk (Q α) m (W o α).1 : ∀ α, ZMod (Q α)),
      (fun α => mk (q α) m (W o α).2 : ∀ α, ZMod (q α)))) := by
    have h1 := hW.comp (w612812 (f := fun α (b : (ZMod m × Fin (Q α / m) × ZMod (Q α)) ×
      (ZMod m × Fin (q α / m) × ZMod (q α))) => Prod.map (mk (Q α) m) (mk (q α) m) b)
      fun α => w860205 (w833804 _ _) (w833804 _ _))
    let e : (∀ α, ZMod (Q α) × ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
        invFun := fun r => fun α => (r.1 α, r.2 α)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w523873 h1 e
  let e2 : (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
      (((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m))) ×
        (∀ α, (Fin (Q α / m) × ZMod (Q α)) × ZMod (q α)) :=
    { toFun := fun w => (((fun α => (w α).1.1, fun α => (w α).2.1), fun α => (w α).2.2.1),
        fun α => (((w α).1.2.1, (w α).1.2.2), (w α).2.2.2))
      invFun := fun r => fun α => ((r.1.1.1 α, (r.2 α).1.1, (r.2 α).1.2), (r.1.1.2 α, r.1.2 α, (r.2 α).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : w369767 (v908891 (fun o => ((fun α => (W o α).1.1 : σ → ZMod m), (fun α => (W o α).2.1 : σ → ZMod m)))
      (fun o α => (W o α).2.2.1)) :=
    w812984 (E' := fun o α => (((W o α).1.2.1, (W o α).1.2.2), (W o α).2.2.2)) (w523873 hW e2)
  obtain ⟨w004449, -, w418712⟩ := w250976.1 h2
  have w399454 : w369767 (v908891 (fun o α => (W o α).2.1) (fun o α => (W o α).2.2.1)) := by
    let w694113 : ((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m)) ≃
        ((σ → ZMod m) × (∀ α, Fin (q α / m))) × (σ → ZMod m) :=
      { toFun := fun r => ((r.1.2, r.2), r.1.1)
        invFun := fun r => ((r.2, r.1.1), r.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w812984 (E' := fun o α => (W o α).1.1) (w523873 h2 w694113)
  have w320070 : ∀ α, w369767 fun o => (W o α).1.2.2 := fun α => by
    let w033666 : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (Q α) × ((ZMod m × Fin (Q α / m)) × (ZMod m × Fin (q α / m) × ZMod (q α))) :=
      { toFun := fun b => (b.1.2.2, ((b.1.1, b.1.2.1), b.2))
        invFun := fun r => ((r.2.1.1, r.2.1.2, r.1), r.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w812984 (E' := fun o => (((W o α).1.1, (W o α).1.2.1), (W o α).2)) (w523873 (w841485 α) w033666)
  have w693917 : ∀ α, w369767 fun o => (W o α).2.2.2 := fun α => by
    let w033666 : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (q α) × ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m))) :=
      { toFun := fun b => (b.2.2.2, (b.1, (b.2.1, b.2.2.1)))
        invFun := fun r => (r.2.1, (r.2.2.1, r.2.2.2, r.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w812984 (E' := fun o => ((W o α).1, ((W o α).2.1, (W o α).2.2.1))) (w523873 (w841485 α) w033666)
  refine ⟨fun o α => mk (Q α) m (W o α).1, fun o α => mk (q α) m (W o α).2, fun o α => (W o α).1.1,
    fun o α => (W o α).2.1, fun o α => (W o α).2.2.1, w611673, w004449, ?_, ?_, ?_, w418712, w399454,
    w908958 w143720 (fun α b => (mk (q α) m b.2, (b.2.1, b.2.2.1))), ?_⟩
  · intro α
    refine (w775159 fun o ho => ?_).trans (w852239 (w320070 α))
    by_contra hb
    exact ho (w812356 hb).symm
  · intro α
    refine (w775159 fun o ho => ?_).trans (w852239 (w693917 α))
    by_contra hb
    exact ho (w812356 hb).symm
  · intro α
    set A : w131897 → ∀ α, ZMod (Q α) := fun o α => mk (Q α) m (W o α).1 with w057948
    set X : w131897 → ∀ α, ZMod (q α) := fun o α => mk (q α) m (W o α).2 with w660390
    set w849025 : w131897 → σ → ZMod m := fun o α => (W o α).1.1 with w626051
    set w870515 : w131897 → σ → ZMod m := fun o α => (W o α).2.1 with w305912
    obtain ⟨hA, hX, w333160⟩ := w250976.1 w611673
    have w238798 : ∀ α, w369767 fun o => A o α := ((w834876 (E := fun α o => A o α)).1 hA).1
    have w111153 : ∀ α, w369767 fun o => X o α := ((w834876 (E := fun α o => X o α)).1 hX).1
    have hI : Indep (fun o => A o α) (fun o => X o α) :=
      w333160.mono (w063112.w733382 A fun a => a α) (w063112.w733382 X fun x => x α)
    have hP : w369767 (v908891 (fun o => A o α) (fun o => X o α)) := w250976.2 ⟨w238798 α, w111153 α, hI⟩
    have w129952 : v780494 (fun o => w849025 o α ≠ w398963 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α := by
      refine (w775159 fun o ho => ?_).trans (w852239 (w320070 α))
      by_contra hb
      exact ho (w812356 hb).symm
    have w669738 : v780494 (fun o => w870515 o α ≠ w398963 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α := by
      refine (w775159 fun o ho => ?_).trans (w852239 (w693917 α))
      by_contra hb
      exact ho (w812356 hb).symm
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
      rw [w698715 _ _ h3]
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
        add_le_add (add_le_add w129952 w669738) (w177404 hP)
  · intro α
    refine (w775159 fun o ho => ?_).trans (w852239 (w693917 α))
    by_contra hb
    apply ho
    simp only [w136914]
    rw [w756957 hb]
    push_cast
    ring

end w920300.w142571
