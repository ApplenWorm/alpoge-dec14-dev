import P.M50056

namespace w439130.w559789
open w439130.w469703 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w026877 {N M : ℕ} (h : N ≤ M) {L : List F} {g : F} : g ∈ w111896 N L → g ∈ w111896 M L :=
  fun ⟨e, he, hg⟩ => ⟨e, fun i => (he i).trans (by exact_mod_cast h), hg⟩
theorem w624235 {N : ℕ} {L : List F} {g : F} : g ∈ w111896 N L → g⁻¹ ∈ w111896 N L := by
  rintro ⟨e, he, rfl⟩
  exact ⟨-e, fun i => by simpa using he i, by simp [Finset.prod_inv_distrib]⟩
theorem w783520 {N : ℕ} {L : List F} {g : F} (n : ℕ) : g ∈ w111896 N L → g ^ n ∈ w111896 (N * n) L := by
  rintro ⟨e, he, rfl⟩
  refine ⟨fun i => e i * n, fun i => ?_, by simp only [← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  rw [abs_mul, Nat.abs_cast]; push_cast; gcongr; exact he i
theorem w169389 {N M : ℕ} {L : List F} {g h : F} (w586492 : g ≠ 0) :
    g ∈ w111896 N L → h ∈ w111896 M L → g * h ∈ w111896 (N + M) L := by
  rintro ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  refine ⟨e + f, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (he i) (hf i)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (L.get i) 0 with z | n
  · have : e i = 0 := by
      by_contra c; exact Finset.prod_ne_zero_iff.1 w586492 i (Finset.mem_univ i) (by rw [z, zero_zpow _ c])
    simp [this]
  · exact (zpow_add₀ n _ _).symm

theorem w999583 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : v407895 D (u i / u j) ∈ w083519 D δ u := by
  unfold w083519
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

noncomputable def v602622 (D : Derivation K F F) (u : Fin 4 → F) (i j n : Fin 4) : F :=
  (u n)⁻¹ ^ 2 * (u i * (u j * v407895 D (u i / u j) ^ 7))
theorem w535065 {w : Valuation F Γ} {u : Fin 4 → F} {n : Fin 4} (h : w (u n) = n746359 w u) (i j : Fin 4) :
    pp D w u i j = w (v602622 D u i j n) := by
  unfold pp v602622
  rw [← h, ← map_pow, ← map_div₀]; congr 1; ring
theorem w635760 (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j n : Fin 4) :
    v602622 D u i j n ∈ w111896 11 (w083519 D δ u) :=
  have m := fun i => w439672 one_pos (w009693 D δ u i)
  w169389 (N := 1 * 2) (M := 1 + (1 + 1 * 7)) (by simp [hu]) (w783520 2 (w624235 (m n)))
    (w169389 (hu i) (m i) (w169389 (hu j) (m j) (w783520 7 (w439672 one_pos (w999583 δ u i j)))))
theorem w848307 (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ f670928 D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem w664948 {u : Fin 4 → F} (s : w897359 D u) (w : Valuation F Γ) : ∃ i j n, w (u n) = n746359 w u ∧
    f670928 D w u = w (v602622 D u i j n) ∧ v602622 D u i j n ≠ 0 := by
  obtain ⟨n, hn⟩ := w571666 w u
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have e : f670928 D w u = w (v602622 D u c.1 c.2 n) := hc.trans (w535065 hn _ _)
  refine ⟨_, _, n, hn, e, fun z => ?_⟩
  obtain ⟨i, j, h⟩ := s.w727026
  have := w848307 (D := D) w u i j
  rw [e, z, w535065 hn] at this
  simp [v602622, v407895, s.ne, h] at this
theorem w001056 {u : Fin 4 → F} {w : Valuation F Γ} {i j n} (hn : w (u n) = n746359 w u)
    (h : ∀ k l, w (v602622 D u k l n) ≤ w (v602622 D u i j n)) : f670928 D w u = w (v602622 D u i j n) :=
  le_antisymm (Finset.sup_le fun c _ => (w535065 hn c.1 c.2).trans_le (h _ _)) ((w535065 hn i j).symm.trans_le (w848307 w u i j))

theorem w047021 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : w875373 (v (u n)) = w875373 (n746359 v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧ -1 ≤ w875373 (v (D g)) - w875373 (v g))
    (f : ∀ i, v121985 v u i = 0 ∨ 7 ≤ v121985 v u i) (n0 : v602622 D u i j n ≠ 0) : 0 ≤ w875373 (v (v602622 D u i j n)) := by
  have w012489 : v407895 D (u i / u j) ≠ 0 := fun z => n0 (by simp [v602622, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => w012489 (by simp [v407895, z])
  have w575353 := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → w875373 (v (a * b)) = w875373 (v a) + w875373 (v b) := fun a b ha hb => by
    rw [map_mul, w295601 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → w875373 (v (a ^ k)) = k * w875373 (v a) := fun a k ha => by
    rw [map_pow, w650837 (by simpa)]
  have a1 := M _ _ w575353 (hu j)
  have a2 := M _ _ w012489 w575353
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show v407895 D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ w575353] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, w291038] at a3
  have := h1 _ d0; have w379032 := f i; have fj := f j
  unfold v121985 at w379032 fj
  rw [v602622, M _ _ (by simp [hu]) (by simp [hu, w012489]), M _ _ (hu i) (by simp [hu, w012489]), M _ _ (hu j) (by simp [w012489]),
    P _ _ (inv_ne_zero (hu n)), P _ _ w012489]
  push_cast; omega

theorem w938968 : w271748 := by
  rintro ⟨⟨⟨hF, -⟩, -⟩, -, -, -, -, -, -, -, -, hE⟩ ho K F _ _ _ _ _ D u s f B hB C I hI ⟨-, ty⟩
  by_contra no
  have sub : ∀ δ q, w982453 D δ u ⊆ w606219 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have cont : ∀ x d, f670928 D ((C.S x).w d) u ≠ 0 ∧ w553964 (f670928 D ((C.S x).w d) u) = w553964 (f670928 D (C.S x).w579066 u) := fun x d => by
    obtain ⟨i, j, n, hn, e, n0⟩ := w664948 s ((C.S x).w d)
    rw [e, w001056 (w312799.2 fun k => v895175.w758913 _ d (w312799.1 hn k)) fun k l =>
      v895175.w758913 _ d ((w535065 hn k l).symm.trans_le ((w848307 _ u k l).trans e.le))]
    exact ⟨by simpa using n0, (C.S x).size _ _⟩
  have stop : ∀ x, (∀ d, 0 ≤ w875373 (f670928 D ((C.S x).w d) u)) → ¬ w492574 u (C.S x) := fun x h m => by
    obtain ⟨t, b, -⟩ := C.w928708 x
    obtain ⟨q, hq⟩ := hF K F D u s _ _ t (by simpa using (C.S x).small) (C.S x).w121116 b.1
    obtain ⟨i, j, n, -, e, n0⟩ := w664948 s (C.S x).w579066
    obtain ⟨σ, z⟩ := ho K F D u s _ q _ ⟨t, b⟩ hq (C.frob x) I hI (ty x) m fun d =>
      (w159508 (cont x d).1 (by rw [e]; simpa using n0)).2 (.inr ⟨(cont x d).2, by rw [e, (C.S x).w342915]; exact h d⟩)
    exact no ⟨σ, x, m, z⟩
  obtain ⟨x, m⟩ := C.w727026 s hB
  obtain ⟨d0⟩ := C.v680926 s hB x
  obtain ⟨Y, -, w448801, hY⟩ := C.max (fun e => f670928 D ((C.S e.1).w e.2) u) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨(cont x d').1, (cont x d').2.trans (cont x d).2.symm⟩, fun h d' => by
      obtain ⟨i, j, n, hn, e, n0⟩ := w664948 s (C.S x).w579066
      have le : ∀ a, w875373 (f670928 D ((C.S x).w a) u) ≤ w875373 ((C.S x).w a (v602622 D u i j n)) := fun a => by
        have := (w535065 (w612662 s.ne _ (stop x h) hn a) i j).symm.trans_le (w848307 (D := D) _ u i j)
        rw [w159508 (by simpa using n0) (cont x a).1, (cont x a).2, e, (C.S x).size] at this
        exact (this.resolve_left (lt_irrefl _)).2
      exact le_antisymm (w091661 ((C.S x).fin _) (fun a => (h a).trans (le a)) ((C.S x).sum _).le d' ▸ le d')
        (h d')⟩)
    (fun e e' he _ => by
      obtain ⟨i, j, n, hn, h, n0⟩ := w664948 s ((C.S e.1).w e.2)
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have tr : ∀ a b : F, b ≠ 0 → b⁻¹ * a ∈ w982453 D ((C.S e.1).δ e.2) u → (C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b →
          (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b := fun a b w277002 hm => by
        have := (t _ (sub _ _ hm)).2.2
        rw [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
          div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
        exact this.1
      have h' := w001056 (w312799.2 fun k => tr _ _ (s.ne n) (div_eq_inv_mul (u k) (u n) ▸ w467370 (by norm_num)
        (w009693 D _ u k) (w009693 D _ u n) (s.ne n)) (w312799.1 hn k)) fun k l => tr _ _ n0
          (w026877 (by norm_num) (w169389 (inv_ne_zero n0) (w624235 (w635760 _ s.ne i j n)) (w635760 _ s.ne k l n)))
          ((w535065 hn k l).symm.trans_le ((w848307 _ u k l).trans h.le))
      rw [h, h']
      exact C.w266572 he (sub _ _ (w026877 (by norm_num) (w635760 _ s.ne i j n))) (by simpa using n0))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      obtain ⟨i, j, n, hn, h, n0⟩ := w664948 s ((C.S e.1).w e.2)
      rw [h]
      rintro (⟨R, h1, h2⟩ | ⟨v, w165243, w733006, h1, -, h3⟩)
      · have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
        have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
        refine (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem ?_ 7))))).2.2.2
        rw [v407895, div_eq_mul_inv (D _), inv_div]
        exact R.mul_mem (h2 _ (q i j)).1 (q j i)
      · have := v323729 s.ne (fun g hg => h3 g (sub _ _ hg)) n
        rw [(h3 _ (sub _ _ (w026877 (by norm_num) (w635760 _ s.ne i j n)))).1]
        refine w047021 s.ne ?_ h1 (f v w165243 w733006) n0
        unfold v121985 at this
        rw [hn] at this; omega)
    (e0 := ⟨x, d0⟩) (cont _ _).1 trivial
  exact stop x (fun d => ((congrArg w875373 (hY ⟨x, d⟩)).trans w448801).ge) m

end w439130.w559789
