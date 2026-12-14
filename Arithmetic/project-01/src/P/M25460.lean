import P.M08656

namespace w595962

open w242173.K Matrix w807688 w823596.w686899 IntermediateField v587365

theorem w545377 {X : Type} {m m' d : ℕ} (P : List X) (o : Fin m → w340002) (v : Fin m → X → w340002)
    (v' : Fin m' → X → w340002) : (∃ G : Fin m' → (Fin d → Fin m) → w340002, (∃ i, ∑ μ, G i μ * ∏ t, o (μ t) ≠ 0) ∧
      ∀ p ∈ P, ∀ i j, (∑ μ, G i μ * ∏ t, v (μ t) p) * v' j p = (∑ μ, G j μ * ∏ t, v (μ t) p) * v' i p) ↔
    ∃ i, (fun b : Fin m' × (Fin d → Fin m) => (if b.1 = i then 1 else 0) * ∏ t, o (b.2 t)) ∉ Submodule.span w340002
      {r | ∃ p ∈ P, ∃ i j, (fun b : Fin m' × (Fin d → Fin m) =>
        ((if b.1 = i then v' j p else 0) - if b.1 = j then v' i p else 0) * ∏ t, v (b.2 t) p) = r} := by
  have e (G : Fin m' × (Fin d → Fin m) → w340002) (i) (c : w340002) (f : (Fin d → Fin m) → w340002) :
      (G ⬝ᵥ fun b => (if b.1 = i then c else 0) * f b.2) = (∑ μ, G (i, μ) * f μ) * c := by
    simp [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm c]
  have e' (G : Fin m' × (Fin d → Fin m) → w340002) (i j) (c c' : w340002) (f : (Fin d → Fin m) → w340002) :
      (G ⬝ᵥ fun b => ((if b.1 = i then c else 0) - if b.1 = j then c' else 0) * f b.2) =
        (∑ μ, G (i, μ) * f μ) * c - (∑ μ, G (j, μ) * f μ) * c' := by
    rw [← e, ← e, ← dotProduct_sub]
    exact congrArg _ (funext fun b => sub_mul _ _ _)
  simp only [w637148, not_forall, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun ⟨G, ⟨i, z⟩, h⟩ => ⟨i, fun b => G b.1 b.2, ?_, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one]⟩,
    fun ⟨i, G, h, z⟩ => ⟨fun i μ => G (i, μ), ⟨i, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one] at z⟩,
      fun p m i j => ?_⟩⟩
  · rintro _ p m i j rfl
    rw [e' _ _ _ _ _ fun μ => ∏ t, v (μ t) p, h p m, sub_self]
  · exact sub_eq_zero.1 ((e' G i j _ _ fun μ => ∏ t, v (μ t) p).symm.trans (h _ p m i j rfl))

noncomputable def v493246 (V : List (List w340002)) (i l : ℕ) : w340002 := (V.getD i []).getD l 0

theorem w879707 (V : List (List w340002)) (i l : ℕ) : v493246 V i l ∈ 0 :: V.flatten := by
  unfold v493246
  rcases lt_or_ge l (V.getD i []).length with h | h
  · rcases lt_or_ge i V.length with k | k
    · refine .tail _ (List.mem_flatten.2 ⟨V.getD i [], ?_, List.getD_eq_getElem _ _ h ▸ List.getElem_mem h⟩)
      exact List.getD_eq_getElem _ _ k ▸ List.getElem_mem k
    · rw [List.getD_eq_default _ _ k] at h
      exact absurd h (Nat.not_lt_zero _)
  · exact List.getD_eq_default _ _ h ▸ .head _

section
variable {g s : ℕ} {P : List (ℕ × ℕ)} (h : P ⊆ List.range (s ^ g * s ^ g) ×ˢ List.range (s ^ g * s ^ g))
  {φ : ℕ × ℕ → Prop}

def w140197 (g s : ℕ) (P : List (ℕ × ℕ)) : Set (w529675 (Fin g) s × w529675 (Fin g) s) :=
  {p | ((v813612 g s p.1 : ℕ), (v813612 g s p.2 : ℕ)) ∈ P}

include h

theorem w724803 : (∀ p ∈ w140197 g s P, φ (v813612 g s p.1, v813612 g s p.2)) ↔ ∀ p ∈ P, φ p := by
  refine ⟨fun k p m => ?_, fun k p m => k _ m⟩
  obtain ⟨a, b⟩ := List.mem_product.1 (h m)
  simpa using k ((v813612 g s).symm ⟨_, List.mem_range.1 a⟩, (v813612 g s).symm ⟨_, List.mem_range.1 b⟩)
    (by simpa [w140197] using m)

theorem w269616 : (∃ p ∈ w140197 g s P, φ (v813612 g s p.1, v813612 g s p.2)) ↔ ∃ p ∈ P, φ p := by
  simpa using (w724803 h (φ := fun p => ¬ φ p)).not

end

theorem w867482 {g k m m' q d : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)}
    (h : P ⊆ List.range ((16 * k * w019135 g k) ^ g * (16 * k * w019135 g k) ^ g) ×ˢ
      List.range ((16 * k * w019135 g k) ^ g * (16 * k * w019135 g k) ^ g)) :
    (w159529 g k m C W ν V O F).w231021 (w159529 g k m' C' W' ν' V' O' F') q d (w140197 _ _ P) ↔
      (∀ x ∈ List.range ((16 * k * w019135 g k) ^ g * (16 * k * w019135 g k) ^ g),
        (∃ t, lift g (16 * k * w019135 g k) x = q • t) → ∃ p ∈ P, p.1 = x) ∧
      ∃ G : Fin m' → (Fin d → Fin m) → w340002, (∃ i, ∑ μ, G i μ * ∏ t, O.getD (μ t) 0 ≠ 0) ∧ ∀ p ∈ P, ∀ i j : Fin m',
        (∑ μ, G i μ * ∏ t, v493246 V (μ t) p.1) * v493246 V' j p.2 = (∑ μ, G j μ * ∏ t, v493246 V (μ t) p.1) * v493246 V' i p.2 := by
  refine and_congr ?_ (exists_congr fun G => and_congr_right' (w724803 h (φ := fun p => ∀ i j : Fin m',
    (∑ μ, G i μ * ∏ t, v493246 V (μ t) p.1) * v493246 V' j p.2 = (∑ μ, G j μ * ∏ t, v493246 V (μ t) p.1) * v493246 V' i p.2)))
  simp only [← w303307 (v813612 _ _), ← w147086, ← w269616 h]
  exact forall₂_congr fun l _ => ⟨fun ⟨_, m⟩ => ⟨_, m, rfl⟩,
    fun ⟨p, m, e⟩ => ⟨p.2, (v813612 _ _).injective (Fin.ext e) ▸ m⟩⟩

variable [Primcodable w340002] [w064767] {α : Type} [Primcodable α] {g k m m' q d s : α → ℕ} {β : α → w340002}
  {C C' : α → List ℕ} {W W' V V' F F' : α → List (List w340002)} {ν ν' O O' : α → List w340002} {P : α → List (ℕ × ℕ)}

omit [Primcodable w340002] [w064767] in
theorem w149267 {σ : Type} [Primcodable σ] {l : α → List σ} {p : α × σ → Prop} (hp : ComputablePred p)
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, p (a, b) := w288997 (r := fun a b => p (a, b)) hp hl

omit [w064767] in
theorem w230533 {i l : α → ℕ} (hV : Computable V) (hi : Computable i) (hl : Computable l) :
    Computable fun a => v493246 (V a) (i a) (l a) := v456483 (v456483 hV hi (const [])) hl (const 0)

theorem w149681 (hm : Computable m) (hm' : Computable m') (hd : Computable d) (hV : Computable V)
    (hV' : Computable V') (hO : Computable O) (hP : Computable P) : ComputablePred fun a =>
      ∃ G : Fin (m' a) → (Fin (d a) → Fin (m a)) → w340002, (∃ i, ∑ μ, G i μ * ∏ t, (O a).getD (μ t) 0 ≠ 0) ∧
        ∀ p ∈ P a, ∀ i j : Fin (m' a), (∑ μ, G i μ * ∏ t, v493246 (V a) (μ t) p.1) * v493246 (V' a) j p.2 =
          (∑ μ, G j μ * ∏ t, v493246 (V a) (μ t) p.1) * v493246 (V' a) i p.2 := by
  classical
  have n := pow hm hd
  have t := mul hm' n
  have one {σ : Type} [Primcodable σ] {π : σ → α} {i : σ → ℕ} {x : σ → w340002} (hπ : Computable π) (hi : Computable i)
      (hx : Computable x) : Computable fun y : σ × ℕ => if y.2 / m (π y.1) ^ d (π y.1) = i y.1 then x y.1 else 0 :=
    w823596.w686899.v947633 (w432057 (v964276 .snd (n.comp (hπ.comp .fst))) (hi.comp .fst)) (hx.comp .fst) (const 0)
  have w117678 {σ : Type} [Primcodable σ] {π : σ → α} (hπ : Computable π) : Computable fun y : (σ × ℕ) × ℕ =>
      v219170 (m (π y.1.1)) (y.1.2 % m (π y.1.1) ^ d (π y.1.1)) y.2 :=
    w623675 (hm.comp (hπ.comp (v206528 .fst))) (v144078 (snd .fst) (n.comp (hπ.comp (v206528 .fst)))) .snd
  have w := w727730 (v377363 (t.comp (Computable.fst (β := ℕ)))) (w307261 (one .fst .snd (const 1)) (w020357 (w727730
    (v377363 (hd.comp (v206528 .fst))) (v456483 (hO.comp (v206528 (v206528 .fst))) (w117678 .fst) (const 0)))))
  have x : Computable fun y : α × (ℕ × ℕ) × ℕ × ℕ => y.2.2 := snd .snd
  have R := w727730 (w758048 hP (w758048 (v377363 hm') (v377363 hm')))
    (w727730 (v377363 (t.comp .fst)) (w307261 (w477626
      (one .fst (v206528 x) (w230533 (hV'.comp .fst) (snd x) (snd (v206528 .snd))))
      (one .fst (snd x) (w230533 (hV'.comp .fst) (v206528 x) (snd (v206528 .snd))))) (w020357 (w727730
        (v377363 (hd.comp (v206528 .fst))) (w230533 (hV.comp (v206528 (v206528 .fst))) (w117678 .fst) (v206528 (v206528 (snd (v206528 .fst)))))))))
  refine (w149267 (w852685 (t.comp .fst) w (R.comp .fst)).not (v377363 hm')).of_eq fun a => ?_
  let e : Fin (m' a) × (Fin (d a) → Fin (m a)) ≃ Fin (m' a * m a ^ d a) :=
    (Equiv.prodCongr (.refl _) finFunctionFinEquiv).trans finProdFinEquiv
  have e₁ (b) : (e b : ℕ) / m a ^ d a = b.1 :=
    congrArg (fun x : Fin _ × Fin _ => (x.1 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have e₂ (b) : (e b : ℕ) % m a ^ d a = finFunctionFinEquiv b.2 :=
    congrArg (fun x : Fin _ × Fin _ => (x.2 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have p : ∀ f : ℕ → w340002, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  refine .trans ?_ (w545377 (P a) (fun i => (O a).getD i 0) (fun i p => v493246 (V a) i p.1)
    fun i p => v493246 (V' a) i p.2).symm
  rw [← w133583 (Equiv.refl _)]
  refine exists_congr fun i => not_congr ((w495690 e).symm.trans (iff_of_eq (congrArg₂ (fun S v => v ∈ Submodule.span w340002 S) ?_ ?_)))
  · ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
    simp only [Prod.exists, List.mem_product, and_assoc, exists_and_left,
      ← w133583 (Equiv.refl (Fin (m' a))), Equiv.refl_apply]
    refine exists₂_congr fun x y => and_congr_right' (exists₂_congr fun i j => Eq.congr_left (funext fun b => ?_))
    simp only [v587365.v377247, w523551, e₁, e₂, p, w052294, Fin.val_inj]
  · funext b
    simp only [Function.comp, w151806, w523551, e₁, e₂, p, w052294, Fin.val_inj, Equiv.refl_apply]

omit [Primcodable w340002] [w064767] in
theorem w946146 (hg : Computable g) (hs : Computable s) (hq : Computable q) (hP : Computable P) :
    ComputablePred fun a => ∀ x ∈ List.range (s a ^ g a * s a ^ g a),
      (∃ t, lift (g a) (s a) x = q a • t) → ∃ p ∈ P a, p.1 = x :=
  w208093 (w377136 (w681831 (hg.comp .fst) (hs.comp .fst) .snd (hq.comp .fst))
    (w149267 (w432057 (v206528 .snd) (snd .fst)) (hP.comp .fst))) (w103860 hg hs)

theorem w416712 (hm : Computable m) (hm' : Computable m') (hβ : Computable β) (hV : Computable V)
    (hV' : Computable V') (hP : Computable P) : ComputablePred fun a => ∀ σ : v419327 ℚ⟮β a⟯, ∀ p ∈ P a, ∃ p' ∈ P a,
      (∀ i j : Fin (m a), σ.1 (v493246 (V a) i p.1) * v493246 (V a) j p'.1 = σ.1 (v493246 (V a) j p.1) * v493246 (V a) i p'.1) ∧
      ∀ i j : Fin (m' a),
        σ.1 (v493246 (V' a) i p.2) * v493246 (V' a) j p'.2 = σ.1 (v493246 (V' a) j p.2) * v493246 (V' a) i p'.2 := by
  obtain ⟨I, hI, image⟩ := w823596.w046291.w252069 w823596.w779189
  have f {V : α → List (List w340002)} (h : Computable V) : Computable fun a => (0 : w340002) :: (V a).flatten :=
    v189870 ((w474244 h .snd).of_eq fun _ => List.flatMap_id') (const 0)
  have Z := v508423 (f hV) (f hV')
  have π : Computable fun y : ((((α × List w340002) × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => y.1.1.1.1.1 := v206528 (v206528 (v206528 (v206528 .fst)))
  have one {m : α → ℕ} {V : α → List (List w340002)} (hm : Computable m) (hV : Computable V) {c : ℕ × ℕ → ℕ}
      (hc : Computable c) := w208093 (w208093 (w432057
        (w307261 (w844281 (Z.comp π) (snd (v206528 (v206528 (v206528 .fst))))
          (w230533 (hV.comp π) (snd .fst) (hc.comp (snd (v206528 (v206528 .fst))))))
          (w230533 (hV.comp π) .snd (hc.comp (snd (v206528 .fst)))))
        (w307261 (w844281 (Z.comp π) (snd (v206528 (v206528 (v206528 .fst))))
          (w230533 (hV.comp π) .snd (hc.comp (snd (v206528 (v206528 .fst))))))
          (w230533 (hV.comp π) (snd .fst) (hc.comp (snd (v206528 .fst))))))
      (v377363 (hm.comp (v206528 (v206528 (v206528 .fst)))))) (v377363 (hm.comp (v206528 (v206528 .fst))))
  refine (w208093 (w208093 (w149267 (w912576 (one hm hV .fst) (one hm' hV' .snd)) (hP.comp (v206528 .fst)))
    (hP.comp .fst)) (hI.comp (v908891 (v189870 (const []) hβ) Z))).of_eq fun a => ?_
  have fix (γ : RingAut w340002) (h : γ (β a) = β a) : ∀ x ∈ ℚ⟮β a⟯, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  have l (γ : RingAut w340002) (i x) := w200499 γ (List.mem_append_left (0 :: (V' a).flatten) (w879707 (V a) i x))
  have l' (γ : RingAut w340002) (i x) := w200499 γ (List.mem_append_right (0 :: (V a).flatten) (w879707 (V' a) i x))
  simp only [image, forall_exists_index, and_imp, List.forall_mem_singleton, ← w303307 (Equiv.refl (Fin _)),
    Equiv.refl_apply]
  refine ⟨fun h σ => ?_, ?_⟩
  · simpa only [l, l'] using h _ σ.1 (σ.2 _ (mem_adjoin_simple_self ℚ _)) rfl
  · rintro h _ γ o rfl
    simpa only [l, l'] using h ⟨γ, fix γ o⟩

theorem w928209 (hg : Computable g) (hk : Computable k) (hm : Computable m) (hm' : Computable m')
    (hq : Computable q) (hd : Computable d) (hβ : Computable β) (hV : Computable V) (hV' : Computable V')
    (hO : Computable O) (w494166 : Computable O') : ComputablePred fun a =>
      (w159529 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).w403563
        (w159529 (g a) (k a) (m' a) (C' a) (W' a) (ν' a) (V' a) (O' a) (F' a)) ℚ⟮β a⟯ (q a) (d a) := by
  classical
  have M := w486935 hg hk
  have T := mul (mul (const 16) hk) M
  have n := w103860 hg T
  have π : Computable fun x : α × List (ℕ × ℕ) => x.1 := .fst
  have τ : Computable fun x : ((α × List (ℕ × ℕ)) × ℕ × ℕ) × ℕ × ℕ => x.1.1.1 := v206528 (v206528 .fst)
  have Q : Computable fun x : α × List (ℕ × ℕ) => x.2.map Prod.swap := w727730 .snd (v908891 (snd .snd) (v206528 .snd))
  have zero := w149267 (w912576 (w644993 (hg.comp (v206528 .fst)) (T.comp (v206528 .fst)) (v206528 .snd))
    (w644993 (hg.comp (v206528 .fst)) (T.comp (v206528 .fst)) (snd .snd)))
    (Computable.snd (α := α) (β := List (ℕ × ℕ)))
  have c := (mul (mul (const 8) hk) M).comp τ
  have double := w208093 (w149267 (w912576
    (w275881 (hg.comp τ) (T.comp τ) (T.comp τ) (v206528 .snd) (v206528 (snd .fst)) (const 2) c)
    (w275881 (hg.comp τ) (T.comp τ) (T.comp τ) (snd .snd) (snd (snd .fst)) (const 2) c)) (snd .fst)) .snd
  refine (w149267 (w912576 (w912576 zero double) (w912576
    (w416712 (hm.comp π) (hm'.comp π) (hβ.comp π) (hV.comp π) (hV'.comp π) .snd) (w912576
      (w912576 (w946146 (hg.comp π) (T.comp π) (hq.comp π) .snd) (w149681 (hm.comp π)
        (hm'.comp π) (hd.comp π) (hV.comp π) (hV'.comp π) (hO.comp π) .snd))
      (w912576 (w946146 (hg.comp π) (T.comp π) (hq.comp π) Q) (w149681 (hm'.comp π)
        (hm.comp π) (hd.comp π) (hV'.comp π) (hV.comp π) (w494166.comp π) Q)))))
    (w995772 (w758048 n n))).of_eq fun a => ?_
  dsimp only
  generalize hs : 16 * k a * w019135 (g a) (k a) = s
  generalize hL : List.range (s ^ g a * s ^ g a) ×ˢ List.range (s ^ g a * s ^ g a) = L
  subst hs
  have w938192 {m m' : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)} (h : P ⊆ L) :=
    w867482 (m := m) (m' := m') (q := q a) (d := d a) C C' W W' V V' F F' ν ν' O O' (hL ▸ h)
  have swap (P : List (ℕ × ℕ)) : Prod.swap ⁻¹' w140197 (g a) (16 * k a * w019135 (g a) (k a)) P =
      w140197 _ _ (P.map Prod.swap) := Set.ext fun p => by simp [w140197]
  have w169351 {P : List (ℕ × ℕ)} (h : P ⊆ L) : P.map Prod.swap ⊆ L := fun _ m => by
    obtain ⟨p, o, rfl⟩ := List.mem_map.1 m
    have := h o
    rw [← hL, List.mem_product] at this ⊢
    exact this.symm
  refine .trans (exists_congr fun P => and_congr List.mem_sublists' Iff.rfl) ⟨fun ⟨P, h, ⟨z, t⟩, u, v, w⟩ => ?_, fun ⟨S, l⟩ => ?_⟩
  · have h := h.subset
    refine ⟨w140197 _ _ P, ?_, ?_, fun σ => ?_, (w938192 _ _ _ _ _ _ _ _ _ _ _ _ h).2 v,
      swap P ▸ (w938192 _ _ _ _ _ _ _ _ _ _ _ _ (w169351 h)).2 w⟩
    · simpa only [← w269616 (hL ▸ h), ← w147086] using z
    · simpa only [← w724803 (hL ▸ h), ← w269616 (hL ▸ h), ← w147086] using t
    · have := u σ
      simp only [← w724803 (hL ▸ h), ← w269616 (hL ▸ h)] at this
      exact this
  · obtain ⟨P, h, rfl⟩ : ∃ P : List (ℕ × ℕ), P.Sublist L ∧ w140197 _ _ P = S :=
      ⟨L.filter fun x => ∃ p ∈ S, ((v813612 _ _ p.1 : ℕ), (v813612 _ _ p.2 : ℕ)) = x, List.filter_sublist,
        Set.ext fun p => by
          simp only [w140197, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, ← hL, List.mem_product, List.mem_range,
            Fin.is_lt, true_and, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff, exists_eq_right]⟩
    refine ⟨P, h, ⟨?_, ?_⟩, fun σ => ?_, (w938192 _ _ _ _ _ _ _ _ _ _ _ _ h.subset).1 l.forward,
      (w938192 _ _ _ _ _ _ _ _ _ _ _ _ (w169351 h.subset)).1 (swap P ▸ l.backward)⟩
    · simpa only [← w269616 (hL ▸ h.subset), ← w147086] using l.zero
    · simpa only [← w724803 (hL ▸ h.subset), ← w269616 (hL ▸ h.subset), ← w147086] using l.double
    · simp only [← w724803 (hL ▸ h.subset), ← w269616 (hL ▸ h.subset)]
      exact l.w050415 σ

end w595962
