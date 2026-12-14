module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M67785
public import P.M63204
public import P.M18884
public import P.M88786
public import P.M33401
public import P.M48861
public import P.M44968
public import P.M38826
public import P.M37323
public import P.M24752
public import P.M17583
public import P.M03106
public import P.M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w949905.w231364

open w883580 w357961 w357961.w080701 w903466

variable (w : w883580.w178017)

private theorem w526910 {sc : w816080} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (J' : w.w514595 sc q' a) {Δ : Type} [Fintype Δ] {c : w131897 → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : w131897 → ZMod q'} (hX' : w369767 X')
    (w658256 : Indep X' c) (κ : Δ → ℤ) {X : w131897 → ZMod q} (hX : w369767 X) {τ₀ : ℝ} (w242663 : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : v780494 (fun o => w136914 X o ≠ κ (c o) + w136914 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ w851296 w.A.tow058570 c) (J'.Y X' ⊞₂ w851296 w.A.tow058570 c) ≤
      50 * sc.e + 4 * w176568 (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.w282656
  have w363424 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 c))
        (w.A.w420401 P (J'.Y X') ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 c)) ≤ 2 * sc.e + 4 * w176568 (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names X hX
    have n₂ : sc.ω.w953472 sc.e _ := J'.names X' hX'
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have w683593 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 w768970) (Nat.cast_nonneg _)).trans sc.w746105
    obtain ⟨E', w783851, w237958, w745764, -⟩ := w467527 hX' w658256 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have w091341 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w363424]
      push_cast
      have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      linarith only [w773064, J'.hat]
    obtain ⟨E, w730890⟩ : ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have w800729 := Indep.w381272 w783851 w237958 (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have w904687 : w369767 E := by rw [w730890]; exact w800729.1
    have w515585 : w239044 (sc.τ / 10) E (fun o => κ (c o) + w136914 X' o) := by
      refine ⟨w904687, ?_⟩
      refine le_trans (w357961.w080701.v724198.w344807 (A := fun ω => E ω ≠ w398963 ((P : ℕ) ^ sc.n) (fun o => κ (c o) + w136914 X' o) ω)
        (B := fun ω => E' ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [w398963] at hB ⊢
      rw [w730890]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, w636585⟩ := J.w624427 w hX P hP
    have w081106 : w239044 (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + w136914 X' o) := w239044.w043208 w636585 hpr
    have w713276 : v780494 (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (w239044.w652197 w081106 w515585).trans (by linarith)
    have hcf := w.w358116 P J.w321324 J.le_one (w239044.w405995 w636585) w904687 w713276 w242663 w683593
    have w074268 : w239044 sc.τ E' (w136914 X') := ⟨w783851, by linarith⟩
    have d₁ := h₁ E₀ (w239044.mono w636585 (by linarith))
    have d₂ := h₂ E' w074268
    have hcone : w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c = w.v439092 P sc.n a E' ⊞₂ w851296 (w.A.res P) c := by
      simp only [w178017.v439092, h7, ↓reduceDIte]
      rw [← (w.core P).w740514 hc, ← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have hs := w883580.Cone.w465249 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.w321324
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) w783851 w237958
      simp only [one_smul] at hs
      rw [w730890]
      exact hs
    rw [w405871 P hc]
    calc dist (w.A.w420401 P (J.Y X) ⊞₂ w851296 (w.A.res P) c) (w.A.w420401 P (J'.Y X') ⊞₂ w851296 (w.A.res P) c)
        ≤ dist (w.A.w420401 P (J.Y X) ⊞₂ w851296 (w.A.res P) c) (w.v439092 P sc.n a E₀ ⊞₂ w851296 (w.A.res P) c) +
          dist (w.v439092 P sc.n a E₀ ⊞₂ w851296 (w.A.res P) c) (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) +
          dist (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) (w.A.w420401 P (J'.Y X') ⊞₂ w851296 (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * w176568 (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * w176568 (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := w340130 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.w487912]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.w935568]
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912])
  have hF0 : (w851296 w.A.tow058570 c).v463997 = 0 := (w.A.tow058570.w292090 (w437213 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have w922682 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := w443747 w hc hsq he he1 (by rw [w922682]; exact hH)
  rw [w922682] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.w560566 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) w892596
  linarith


end w920300.w949905.w231364

namespace w920300.w949905

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w494370 {A : v746865} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w000431 {A : v746865} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w494370 _ _ _

theorem w729184 {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] :
    v527728 (fun z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) => w961946 z.1 z.2) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) // w961946 z.1 z.2 = c} ≃ (∀ α, ZMod (Q α)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun α => c α - ((b α).val : ZMod (Q₀ α)), b), by
        funext α; simp [w961946]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        ext α <;> simp [w961946]
      right_inv := fun b => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem w030542 (M m : ℕ) [NeZero M] [NeZero m] :
    v527728 (fun z : ZMod M × ZMod m => z.1 + ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 + ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private def w979688 (Q₀ Q : σ → ℕ) : (∀ α, ZMod (Q₀ α) × ZMod (Q α)) ≃ (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) where
  toFun f := (fun α => (f α).1, fun α => (f α).2)
  invFun p := fun α => (p.1 α, p.2 α)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem w386162 {M m : ℕ} [NeZero M] (hmM : m ≤ M) {W : w131897 → ZMod M} (hW : w369767 W) :
    v780494 (fun o => M - m ≤ (W o).val) ≤ (m : ℝ) / M := by
  classical
  have h := w357961.w075803.w110713.w856947 hW (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
  have hc : (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val).card ≤ m := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
      (t := Finset.Ico (M - m) M) ZMod.val (fun c hc => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hc, ZMod.val_lt c⟩) (ZMod.val_injective M).injOn
    simpa [Nat.card_Ico, Nat.sub_sub_self hmM] using this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.card] at h
  refine h.trans ?_
  gcongr

theorem w303273 (_hT : w841544 sc) (w124047 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q₀ Q : σ → ℕ}
    [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.w514595 sc (Q₀ α) (a α))
    (J : ∀ α, w.w514595 sc (Q α) (a α)) :
    w623087 (w062687 1 Prod.fst (v663963 _ (w729184 (Q₀ := Q₀) (Q := Q)) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)))
      (w062687 1 Prod.fst (v663963 Prod.snd w650351 (w889322.v361912 fun α => (J α).tow223076.tow889322)))
      (Fintype.card σ * (50 * sc.e + 4 * w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) := by
  intro Z w512847
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have w414016 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w216720 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hU : w369767 fun ω α => ((Z ω).1 α, (Z ω).2 α) :=
    w369767.comp w512847 (w080701.w546029 (w979688 Q₀ Q).symm)
  obtain ⟨hV1, w922893⟩ := w834876.1 hU
  have w527015 : ∀ α, w369767 fun ω => (Z ω).1 α := fun α => (w250976.1 (hV1 α)).1
  have hbu : ∀ α, w369767 fun ω => (Z ω).2 α := fun α => (w250976.1 (hV1 α)).2.1
  have w703229 : ∀ α, Indep (fun ω => (Z ω).1 α) (fun ω => (Z ω).2 α) := fun α => (w250976.1 (hV1 α)).2.2
  have w815779 : ∀ α, w369767 fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    w369767.comp (hV1 α) (w030542 (Q₀ α) (Q α))
  have w038899 : ∀ α, Q α ≤ Q₀ α := fun α => by
    have h1 : (Q α : ℝ) ≤ Q α * sc.T ^ 4 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans (hQ α)
  have w776071 : ∀ α, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
        w851296 w.A.tow058570 (fun ω => (Z ω).1 α))
      ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ w851296 w.A.tow058570 (fun ω => (Z ω).1 α)) ≤
      50 * sc.e + 4 * w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := fun α => by
    have hcard : (Fintype.card (ZMod (Q₀ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      have w307765 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [← Real.exp_log w307765]
      refine Real.exp_le_exp.2 ((w002768 α).trans ?_)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    have w242663 : 2 * (sc.T ^ 4)⁻¹ + sc.τ ≤ 1 / 2 := by
      have he := sc.w126749
      have he1 := sc.w424259
      have hτ := sc.w840497
      have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : (sc.e / sc.T) ^ 4 ≤ 1 / 100 := by
        have h3 : sc.e / sc.T ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1 (by norm_num)
          _ ≤ 1 / 100 := by rw [pow_one]; exact h3
      have h4 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
        rw [inv_le_comm₀ w216720 (by norm_num)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w414016 4]
      linarith
    have hpr : v780494 (fun o => w136914 (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) o ≠
        (fun c : ZMod (Q₀ α) => (c.val : ℤ)) ((Z o).1 α) + w136914 (fun ω => (Z ω).2 α) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
      refine (w357961.w080701.v724198.w344807 (B := fun o => Q₀ α - Q α ≤ ((Z o).1 α).val) fun o h => ?_).trans
        ((w386162 (w038899 α) (w527015 α)).trans ?_)
      · by_contra hlt
        push Not at hlt
        apply h
        have hb : (((Z o).2 α).val : ℕ) < Q α := ZMod.val_lt _
        have hb' : ((((((Z o).2 α).val : ℕ) : ZMod (Q₀ α))).val) = ((Z o).2 α).val :=
          ZMod.val_cast_of_lt (lt_of_lt_of_le hb (w038899 α))
        simp only [w136914]
        rw [ZMod.val_add_of_lt (by rw [hb']; omega), hb']
        push_cast
        ring
      · have w307765 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        rw [div_le_iff₀ w307765]
        have h5 : (Q α : ℝ) ≤ (sc.T ^ 4)⁻¹   * Q₀ α := by
          rw [inv_mul_eq_div, le_div_iff₀    w216720]; exact hQ α
        nlinarith [inv_nonneg.2 w216720.le]
    exact w231364.w526910 w (J₀ α) (J α) (w527015 α).1 hcard (hbu α) (w703229 α).symm
      (fun c : ZMod (Q₀ α) => (c.val : ℤ)) (w815779 α) w242663 hpr
  have w694585 : w380137 fun α ω => (Z ω).1 α := w908958 w922893 fun α => Prod.fst
  have w102697 : w851296 w.A.tow058570 (fun ω => (Z ω).1) =
      w381257 Finset.univ fun α => w851296 w.A.tow058570 (fun ω => (Z ω).1 α) := by
    have h := w582714 w.A.tow058570 ⟨(2 : ℚ), by norm_num, by norm_num⟩ w694585 (fun α => (w527015 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold w883580.w392675
    refine w660159 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (w851296 w.A.tow058570 (fun ω => (Z ω).1 α)).v463997 = 0 ∧
      v050344 (fun ω => ((Z ω).1 α, (Z ω).2 α)) (w851296 w.A.tow058570 (fun ω => (Z ω).1 α)) := fun α =>
    ⟨w538099 _ (w527015 α).1, (w866599 (w527015 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hJ₀ : ∀ α, ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))).v463997 = 0 ∧
      v050344 (fun ω => ((Z ω).1 α, (Z ω).2 α))
        ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) := fun α =>
    ⟨(J₀ α).tow223076.mean _ (w815779 α), ((J₀ α).tow223076.fix _ (w815779 α)).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]⟩
  have w513829 : ∀ α, ((J α).Y (fun ω => (Z ω).2 α)).v463997 = 0 ∧
      v050344 (fun ω => ((Z ω).1 α, (Z ω).2 α)) ((J α).Y (fun ω => (Z ω).2 α)) := fun α =>
    ⟨(J α).tow223076.mean _ (hbu α), ((J α).tow223076.fix _ (hbu α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have w575353 := w154686 w922893 hJ₀ hF
  have r1 := w154686 w922893 w513829 hF
  change dist (w381257 Finset.univ (fun α => (J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 (fun ω => (Z ω).1))
    (w381257 Finset.univ (fun α => (J α).Y (fun ω => (Z ω).2 α)) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 (fun ω => (Z ω).1)) ≤ _
  rw [one, w102697, w575353.1, r1.1]
  refine (w000431 _ _ _).trans ?_
  calc ∑ α ∈ Finset.univ, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
          w851296 w.A.tow058570 (fun ω => (Z ω).1 α))
        ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ w851296 w.A.tow058570 (fun ω => (Z ω).1 α))
      ≤ ∑ _α : σ, (50 * sc.e + 4 * w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
        Finset.sum_le_sum fun α _ => w776071 α
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end w920300.w949905
