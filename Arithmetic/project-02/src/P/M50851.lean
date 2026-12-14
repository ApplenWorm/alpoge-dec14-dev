import P.M83949

noncomputable section

namespace w439130.w618655

open MvPolynomial Module w902588 w848704 w893729 w506110 w824234 Encodable V.w052580
open scoped Classical

namespace w058863

theorem w884781 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : w027625 b R) (le : b ≤ b') : w027625 b' R :=
  let ⟨E, v, l, h⟩ := h; ⟨E, v, l.trans le, h⟩

theorem w628078 {V : Type} (q : Prop) (u : V) : w467944 (if q then 0 else X u : MvPolynomial V ℤ) ≤ 2 := by
  split_ifs
  · simp [w467944]
  · simp [w467944, support_X]

theorem w508774 {k I ι : Type} [Zero k] [Finite I] [Finite ι] (g : k → ℝ) (h0 : g 0 = 0) (hg : ∀ c, 0 ≤ g c)
    (a : ι → k) (e : I → ι) (h : ∀ i ∉ Set.range e, a i = 0) : ⨆ i, g (a i) = ⨆ i, g (a (e i)) := by
  refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => hg _))
    (Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun i => g (a i)) (e i)) (Real.iSup_nonneg fun _ => hg _))
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    exact le_ciSup (Finite.bddAbove_range fun i => g (a (e i))) i
  · rw [h i hi, h0]
    exact Real.iSup_nonneg fun _ => hg _

theorem w156829 {L Ω I ι : Type} [Field L] [Field Ω] [Algebra L Ω] [Finite I] [Finite ι] (τ : Ω) (a : ι → Ω) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) : v858588 L τ a = v858588 L τ fun i => a (e i) :=
  congrArg v463997 (funext fun b => congrArg Real.log
    (w508774 (fun c => (b.1 c : ℝ)) (by simp) (fun _ => NNReal.coe_nonneg _) a e h))

theorem w838325 (hP : v010040.w110534) {I ι : Type} [Finite I] [Finite ι] (a : ι → w687479) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) {s : I → w687479} (hs : ∀ i, a (e i) = s i) (h0 : s ≠ 0) : v319926 a = v319926 s := by
  obtain rfl : (fun i => a (e i)) = s := funext hs
  obtain ⟨E, _, _, _, T, hE⟩ := w693740 hP ι a
  have h1 := ((hP.sum E T ι a hE).1 fun z => h0 (by rw [z]; rfl)).2
  have h2 := ((hP.sum E T I _ fun i => hE (e i)).1 h0).2
  rw [show (fun v : AbsoluteValue w687479 ℝ => Real.log (⨆ i, v (a i))) = fun v => Real.log (⨆ i, v (a (e i))) from
    funext fun v => congrArg Real.log (w508774 v v.map_zero v.nonneg a e h), h2] at h1
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem w069846 {k I : Type} [Zero k] {r : ℕ} (a : ℕ → k) (e : I → Fin r) (h : ∀ i ∉ Set.range e, a i = 0)
    (h0 : ∃ i < r, a i ≠ 0) : (fun i => a (e i)) ≠ 0 := by
  obtain ⟨i, hi, h0⟩ := h0
  intro z
  refine h0 (by_cases (p := ⟨i, hi⟩ ∈ Set.range e) (fun ⟨j, hj⟩ => ?_) (h ⟨i, hi⟩))
  have := congrFun z j
  rwa [hj] at this

variable {I J : Type} {r : ℕ} (w790517 : I → Fin r) (w683407 : J → Fin r)

def v952775 : I ⊕ J → ℕ := Sum.elim (fun i => 2 * w790517 i) fun j => 2 * w683407 j + 1

theorem w172168 : ∀ v, v952775 w790517 w683407 v < 2 * r
  | .inl i => by have := (w790517 i).2; simp only [v952775, Sum.elim_inl]; omega
  | .inr i => by have := (w683407 i).2; simp only [v952775, Sum.elim_inr]; omega

theorem w337542 (hI : w790517.Injective) (w513829 : w683407.Injective) : (v952775 w790517 w683407).Injective := by
  rintro (i | i) (j | j) h <;> simp only [v952775, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hI (Fin.ext (by omega) : w790517 i = w790517 j)]
  · omega
  · omega
  · rw [w513829 (Fin.ext (by omega) : w683407 i = w683407 j)]

theorem v758983 {k : Type} [Zero k] {x : ℕ → k} (h : ∀ u < 2 * r, u ∉ Set.range (v952775 w790517 w683407) → x u = 0) :
    (∀ i ∉ Set.range w790517, x (2 * i) = 0) ∧ ∀ i ∉ Set.range w683407, x (2 * i + 1) = 0 := by
  refine ⟨fun i hi => h _ (by omega) ?_, fun i hi => h _ (by omega) ?_⟩ <;> rintro ⟨j | j, hj⟩ <;>
    simp only [v952775, Sum.elim_inl, Sum.elim_inr] at hj
  · exact hi ⟨j, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact hi ⟨j, Fin.ext (by omega)⟩

theorem v775217 {G : ℕ → ℕ} (hG : w088453 G) {R : (I ⊕ J → ℂ) → Prop} {c : ℕ} (h : w027625 c R) : ∃ E : List v107705,
    encode E ≤ G (G (c + G 2 + (2 * r + 1)) + 2 * r) ∧ ∀ x, Proj E r x ↔ R (x ∘ v952775 w790517 w683407) ∧
      ∀ u < 2 * r, u ∉ Set.range (v952775 w790517 w683407) → x u = 0 := by
  let e : I ⊕ J → Fin (2 * r) := fun v => ⟨_, w172168 w790517 w683407 v⟩
  have h1 := hG.all (Fin (2 * r)) (Option (Fin (2 * r))) (fun o y => o.elim (R (y ∘ e)) fun u =>
    aeval y (if u.1 ∈ Set.range (v952775 w790517 w683407) then 0 else X u : MvPolynomial _ ℤ) = 0) (c + G 2 + (2 * r + 1))
    (by simp) fun o => by
      cases o with
      | none => exact w884781 (h.w876644 e) (by omega)
      | some u => exact w884781 (hG.zero _ _ 2 (by convert w628078 _ u)) (by omega)
  obtain ⟨E, le, hE⟩ := hG.order _ _ Fin.val _ (w884781 h1 (Nat.le_add_right _ (2 * r))) fun v => by omega
  refine ⟨E, le, fun x => ?_⟩
  have e1 (y : ℕ → ℂ) : (fun i => if i < 2 * r then x i else y i) ∘ (Fin.val : Fin (2 * r) → ℕ) = x ∘ Fin.val :=
    funext fun i => ite_eq_left i.2
  simp only [Proj, ← hE, e1, exists_const, Option.forall, Option.elim]
  refine and_congr Iff.rfl ⟨fun h u hu hr => ?_, fun h u => ?_⟩
  · have := h ⟨u, hu⟩
    rwa [ite_eq_right hr, aeval_X] at this
  · split_ifs with hr
    · exact map_zero _
    · rw [aeval_X]
      exact h u u.2 hr

theorem v710062 (I : Type) [Finite I] {r : ℕ} (h : Nat.card I ≤ r) : ∃ e : I → Fin r, e.Injective :=
  ⟨Fin.castLE h ∘ Finite.equivFin I, (Fin.castLE_injective h).comp (Finite.equivFin I).injective⟩

end w058863

open w058863 in
theorem w945949 : w066444 := by
  rintro hP ⟨G, w055576, hG⟩ - - ⟨W, ⟨B, w010438, w734432, hB⟩, hW⟩ - hS P _ I J _ _ R m w254510 w623488 ⟨c, w525304, hc⟩ tm
  have w144969 := w733139.w366159 w010438
  obtain ⟨r, tr, hr⟩ : ∃ r : P → ℕ, w733139 r ∧ ∀ π, r π = Nat.card (I π) + Nat.card (J π) :=
    ⟨_, w254510.2.add w623488.2, fun _ => rfl⟩
  replace w525304 : w733139 (α := P) c := w525304
  have t2 := (w733139.const 2).mul tr
  refine ⟨fun π => (B (G (G (c π + G 2 + (2 * r π + 1)) + 2 * r π) + r π + (m π + 1)) + 2).factorial,
    ((w144969.comp (((w055576.comp ((w055576.comp ((w525304.add (.const _)).add (t2.add (.const 1)))).add t2)).add tr).add
      (tm.add (.const 1)))).add (.const 2)).v038148.v508012, fun π hb σ s hs t ht' hR => ?_⟩
  obtain ⟨R', d, hR'⟩ := hc π
  have d' : w027625 (c π) (R π) := by
    rcases isEmpty_or_nonempty (I π) with h | h
    · exact absurd (Subsingleton.elim _ _) hs
    have := d.w876644 (Sum.elim Empty.elim id : Empty ⊕ (I π ⊕ J π) → I π ⊕ J π)
    convert this using 2 with y
    exact hR' (⟨⟩, y) _ ⟨trivial, rfl⟩
  obtain ⟨w790517, hI⟩ := v710062 (I π) (r := r π) (by rw [hr]; omega)
  obtain ⟨w683407, w513829⟩ := v710062 (J π) (r := r π) (by rw [hr]; omega)
  obtain ⟨E, le, hE⟩ := v775217 w790517 w683407 hG d'
  let y : ℕ → w687479 := Function.extend (v952775 w790517 w683407) (Sum.elim s t) 0
  have w223984 (v) : y (v952775 w790517 w683407 v) = Sum.elim s t v := (w337542 w790517 w683407 hI w513829).extend_apply _ _ v
  have w253539 (u) (h : u ∉ Set.range (v952775 w790517 w683407)) : y u = 0 := Function.extend_apply' _ _ _ h
  obtain ⟨p1, p2⟩ := v758983 w790517 w683407 fun u _ => w253539 u
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨j₀, w095346⟩ := Function.ne_iff.1 ht'
  have l1 : y (2 * w790517 i₀) ≠ 0 := fun h => hi₀ ((w223984 (.inl i₀)).symm.trans h)
  have w079641 : y (2 * w683407 j₀ + 1) ≠ 0 := fun h => w095346 ((w223984 (.inr j₀)).symm.trans h)
  obtain ⟨n, hn⟩ := hW E (r π) (m π + 1) (fun L τ b x w322294 lx => by
      obtain ⟨hx, w594299⟩ := (hE x).1 w322294
      obtain ⟨w087246, w105579⟩ := v758983 w790517 w683407 w594299
      rw [w156829 τ _ w790517 w087246, w156829 τ _ w683407 w105579]
      refine hb L τ b _ (w069846 (fun i => x (2 * i)) w790517 w087246 lx.1) _ (w069846 (fun i => x (2 * i + 1)) w683407 w105579 lx.2) ?_
      convert hx using 1
      funext v
      cases v <;> rfl) (σ ∘ y)
    ((hE _).2 ⟨by rwa [Function.comp_assoc, show y ∘ v952775 w790517 w683407 = _ from funext w223984],
      fun u _ h => by rw [Function.comp, w253539 u h, map_zero]⟩)
    ⟨⟨_, (w790517 i₀).2, (map_ne_zero σ).2 l1⟩, _, (w683407 j₀).2, (map_ne_zero σ).2 w079641⟩
  have key := hS σ _ _ _ _ y ⟨⟨_, (w790517 i₀).2, l1⟩, _, (w683407 j₀).2, w079641⟩ hn
  rw [w838325 hP _ w790517 p1 (fun i => w223984 (.inl i)) hs, w838325 hP _ w683407 p2 (fun i => w223984 (.inr i)) ht'] at key
  have h1 := (hP.part.1 _ _ (Sum.elim s t) (fun i : Fin (2 * r π) => y i) fun u => by
    by_cases h : u.1 ∈ Set.range (v952775 w790517 w683407)
    · obtain ⟨v, w573381⟩ := h
      exact .inr (.inr ⟨v, by rw [← w573381, w223984]⟩)
    · exact .inl (w253539 u h)).2
  refine key.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by positivity))) ?_)
  exact Nat.cast_le.2 (Nat.factorial_le (Nat.add_le_add_right ((hB _).trans (w734432 (by rw [w214079]; omega))) 2))

end w439130.w618655
