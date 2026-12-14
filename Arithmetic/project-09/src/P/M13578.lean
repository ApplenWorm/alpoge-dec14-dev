import P.M70967

noncomputable section

namespace w439130.w824234

open NumberField Module Height V.w052580

namespace w871674

theorem w392457 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem w124206 {F : Type} [Field F] [NumberField F] {N : ℕ} (y : Fin N → F) (t : F) {b : Fin N}
    (hb : y b ≠ 0) : logHeight y ≤ logHeight (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) := by
  rw [← logHeight_smul_eq_logHeight y (inv_ne_zero hb)]
  have e : (y b)⁻¹ • y = (Fin.cons 1 (Fin.cons t ((y b)⁻¹ • y)) : Fin (N + 1 + 1) → F) ∘ fun j => j.succ.succ := by
    funext j
    simp
  rw [e]
  exact logHeight_comp_le _ _

end w871674

open w871674 in
theorem w157048 : w871674 := by
  intro _ w974015 hDL w762939 hS w932139 hPG
  obtain ⟨E, hE, w829412⟩ := w682138 hDL w762939
  obtain ⟨c, hc, P, hP, hPs⟩ := hS
  let Q : ((ℕ × v107705 × List v107705 × List v107705) × ℕ) × (List ℕ × ℕ) → Prop := fun q =>
    ∀ b < q.1.1.1, P ((q.1.1.1 + 1, E (q.1.1, b)), q.2.1.getD b 0) ∧ c (q.2.1.getD b 0) q.1.2 ≤ q.2.2
  have hgd : Computable fun r : (((ℕ × v107705 × List v107705 × List v107705) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      r.1.2.1.getD r.2 0 :=
    (Primrec.list_getD 0).to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have w379370 : Computable fun r : (((ℕ × v107705 × List v107705 × List v107705) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) :=
    ((Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))).pair
      (hE.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))).pair hgd
  have hQ : REPred Q :=
    w974015.w453425 (P := fun r : (((ℕ × v107705 × List v107705 × List v107705) × ℕ) × (List ℕ × ℕ)) × ℕ =>
      P ((r.1.1.1.1 + 1, E (r.1.1.1, r.2)), r.1.2.1.getD r.2 0) ∧ c (r.1.2.1.getD r.2 0) r.1.1.2 ≤ r.1.2.2)
      (n := fun q => q.1.1.1) (w974015.and (w974015.comp hP w379370) (ComputablePred.to_re (w696983
        (hc.comp hgd (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
  obtain ⟨g, hg, w298011⟩ := w974015.choice hQ
  refine ⟨fun a => (g a).map Prod.snd, hg.map (Computable.snd.comp Computable.snd), ?_⟩
  intro N w G H θ hw hθ hG hH hyp d
  have hgen : ∀ b < N, ∃ s, P ((N + 1, E ((N, w, G, H), b)), s) := fun b hb =>
    (hPs (N + 1) (E ((N, w, G, H), b))).2 fun x hx =>
      w358638 w932139 hPG hDL w762939 hw hθ hG hH hyp hb ((w829412 _ x).mpr hx)
  choose s hs using fun b : Fin N => hgen b b.2
  have hex : Q (((N, w, G, H), d), (List.ofFn s, ∑ b : Fin N, c (s b) d)) := by
    intro b hb
    dsimp only
    have e : (List.ofFn s).getD b 0 = s ⟨b, hb⟩ := by simp [List.getD_eq_getElem?_getD, hb]
    rw [e]
    exact ⟨hs ⟨b, hb⟩, Finset.single_le_sum (f := fun b => c (s b) d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)⟩
  have hdom : (g ((N, w, G, H), d)).Dom := (w298011 _).2 ⟨_, hex⟩
  have hp := Part.get_mem hdom
  set p := (g ((N, w, G, H), d)).get hdom
  have hQp := (w298011 _).1 p hp
  refine ⟨p.2, Part.mem_map Prod.snd hp, ?_⟩
  intro F _ _ t hd ht y hy
  obtain ⟨w986095, w157985⟩ := hy
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (w392457 F)
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨hPb, hcb⟩ := hQp b b.2
  obtain ⟨σ, hσ⟩ := w252295 (F := F) (t := t) (θ := θ) hw (by rw [w134314]; exact ht) (by rw [w134314]; exact hθ)
  set y' : Fin (N + 1) → F := Fin.cons t ((y b)⁻¹ • y) with hy'
  set zc : Fin N → ℂ := (σ (y b))⁻¹ • (σ ∘ y) with w100591
  let x : ℕ → ℂ := fun i => if h : i < N + 1 then σ (y' ⟨i, h⟩) else 0
  have hx0 : x 0 = σ t := by simp [x, y']
  have hxs : ∀ j : Fin N, x (j + 1) = zc j := fun j => by
    have hj : (j : ℕ) + 1 < N + 1 := by omega
    simp only [x, hj, ↓reduceDIte]
    show σ (y' j.succ) = _
    simp [y', zc, map_inv₀]
  have w592256 : trunc N x = v749107 θ zc := by
    rw [w343182, hx0, hσ]
    congr 1
    funext j
    exact hxs j
  have w428092 : ∀ e : v107705, e.val (v749107 θ (σ ∘ y)) = σ (e.val (v749107 t y)) := fun e => by
    rw [w820787]
    congr 1
    funext i
    rw [Function.comp_apply, v780369 _ (map_zero σ), hσ]
  have w359668 : σ (y b) ≠ 0 := (map_ne_zero σ).mpr hb
  have w029413 : σ ∘ y = σ (y b) • zc := by
    funext j
    simp only [w100591, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ w359668, one_mul]
  have w382856 : zc ∈ w410638 θ N G := hG _ _ fun e he => by
    show e.val (v749107 θ (σ ∘ y)) = 0
    rw [w428092, show e.val (v749107 t y) = 0 from w986095 e he, map_zero]
  have w787437 : ∃ e ∈ H, e.val (v749107 θ zc) ≠ 0 := by
    by_contra h
    push Not at h
    have h' := hH (σ (y b)) zc h
    rw [← w029413] at h'
    exact w157985 fun e he => (map_eq_zero σ).mp ((w428092 e).symm.trans (h' e he))
  have hx : w289150 ((N, w, G, H), b) x := by
    show (w.val fun _ => x 0) = 0 ∧ (∀ e ∈ G, e.val (trunc N x) = 0) ∧ (∃ e ∈ H, e.val (trunc N x) ≠ 0) ∧
      x (b + 1) = 1
    rw [w592256, hx0, hσ, hxs b]
    exact ⟨hθ, w382856, w787437, by simp [zc, w359668]⟩
  have w800715 := (hPs (N + 1) (E ((N, w, G, H), b))).1 _ hPb x ((w829412 _ x).mp hx) F σ y'
    fun j => by simp only [x, j.2, ↓reduceDIte, Fin.eta]
  rw [hd] at w800715
  calc logHeight y ≤ logHeight (Fin.cons 1 y' : Fin (N + 1 + 1) → F) := w124206 y t hb
    _ ≤ _ := w800715
    _ ≤ p.2 * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (w392457 F)

end w439130.w824234
