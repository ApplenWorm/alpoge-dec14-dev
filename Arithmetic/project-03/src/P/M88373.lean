module
public import P.M44444
public import P.M35996
public import P.M88644
public import P.M06849

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w774522
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype

theorem w936188 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (D : Derivation ℚ K K) (w : ι → K)
    (P : MvPolynomial ι ℤ) : D (aeval w P) = ∑ j, aeval w (pderiv j P) * D (w j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : aeval w (C a : MvPolynomial ι ℤ) = algebraMap ℚ K a := by simp
    simp [this, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Pi.single_apply, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [mul_comm, mul_left_comm, add_comm]

theorem w371354 {ι : Type} (β : ι → Unit) {ρ : MvPolynomial ι ℤ} {k : ℕ}
    (h : ρ.IsHomogeneous k) : ρ.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (fun _ => k) := by
  intro d hd
  have h1 : (Finsupp.weight (1 : ι → ℕ)) d = k := h hd
  funext u
  rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Subsingleton.elim (β i) u]

theorem w434408 {ι : Type} (β : ι → Unit) {H : MvPolynomial ι ℤ} {k : Unit → ℕ}
    (h : H.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) : H.IsHomogeneous (k ()) := by
  intro d hd
  have h1 := congrFun (h hd) ()
  rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Subsingleton.elim (β i) ()]

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, w573381⟩ := hx
  exact ⟨H, h0, w586498 h hb, w573381⟩

theorem w930930 {τ θ L L' : Type} [Fintype τ] [DecidableEq τ] [Field L] [Field L'] [Algebra L L']
    (x : θ → L') (v : τ → θ → L') (u : Option τ → θ → L) (c : τ → L)
    (h1 : ∀ t j, v t j = algebraMap L L' (u (some t) j))
    (h2 : ∀ j, x j = algebraMap L L' (u none j + ∑ t, c t * u (some t) j)) (I : Option τ → θ) :
    w290733 x v I = algebraMap L L' (Matrix.of fun s t => u s (I t)).det := by
  classical
  let N : Matrix (Option τ) (Option τ) L := Matrix.of fun s t => u s (I t)
  have hM : (Matrix.of fun s t : Option τ => s.elim x v (I t)) =
      (algebraMap L L').mapMatrix (N.updateRow none (∑ k, (Option.elim k 1 c) • N k)) := by
    ext s t
    cases s with
    | none => simp [N, h2, Fintype.sum_option, Matrix.updateRow_self, Finset.sum_apply]
    | some t' => simp [N, h1, Matrix.updateRow_ne]
  rw [w290733, hM, ← RingHom.map_det, Matrix.det_updateRow_sum]
  simp [N]

theorem w221606 (hH : w089526) (hD : w544469) : w774522 := by
  classical
  intro G G' hL hT hS s θ _ E _ L L' _ _ _ _ _ w a₀ T w107538 y v w795580 hgen
  have hG : w767388 G := hL.1
  have w875132 : v074912.v114827 G := hT.1.1.2.2.2.2.2.2.1
  have w912555 : v074912.v047363 G := hT.1.1.2.2.2.2.2.2.2.2.1
  set x : θ → L' := algebraMap L L' ∘ y with hx
  have hinj : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  have halg : ∀ (ι : Type) (z : ι → L) (q : MvPolynomial ι ℤ),
      aeval (algebraMap L L' ∘ z) q = algebraMap L L' (aeval z q) := fun _ z q => aeval_algebraMap_apply L' z q
  have spec : ∀ f : MvPolynomial (θ ⊕ E.τ × θ) ℤ, aeval (Sum.elim w fun q => w107538 q.1 (w q.2)) f = 0 →
      aeval (Sum.elim x fun q => v q.1 q.2) f = 0 := hgen.w312409
  have w997362 : w440010 w x := by
    intro f hf
    have := spec (rename Sum.inl f) (by rw [aeval_rename]; simpa using hf)
    rw [aeval_rename] at this
    simpa using this
  have w539612 : ∀ f : MvPolynomial θ ℤ, aeval w f = 0 → aeval y f = 0 := by
    intro f hf
    apply hinj
    rw [← halg, map_zero]
    exact w997362 f hf
  have w421401 : ∀ t, w (T t) = E.y t := fun t => congrFun hgen.free t
  have ha₀ : y a₀ = 1 := by
    have := w539612 (X a₀ - 1) (by simp [hgen.one])
    simpa [sub_eq_zero] using this
  have w249976 : Function.Injective T := by
    have : Function.Injective (w ∘ T) := by rw [hgen.free]; exact E.indep.injective
    exact this.of_comp
  have w786908 : ∀ t, T t ≠ a₀ := by
    intro t h
    apply E.indep.transcendental t
    rw [← w421401 t, h, hgen.one]
    exact isAlgebraic_one
  let ν : Type := {l : θ // l ≠ a₀ ∧ ∀ t, T t ≠ l}
  let f : Option E.τ ⊕ ν → θ := Sum.elim (fun o => o.elim a₀ T) Subtype.val
  have hfi : Function.Injective f := by
    rintro ((_ | t) | l) ((_ | t') | l') h <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Option.elim] at h
    · rfl
    · exact absurd h.symm (w786908 t')
    · exact absurd h.symm l'.2.1
    · exact absurd h (w786908 t)
    · rw [w249976 h]
    · exact absurd h (l'.2.2 t)
    · exact absurd h l.2.1
    · exact absurd h.symm (l.2.2 t')
    · rw [Subtype.ext h]
  have w596599 : Function.Surjective f := by
    intro j
    by_cases hj : j = a₀
    · exact ⟨.inl none, hj.symm⟩
    by_cases ht : ∃ t, T t = j
    · obtain ⟨t, rfl⟩ := ht
      exact ⟨.inl (some t), rfl⟩
    · exact ⟨.inr ⟨j, hj, fun t h => ht ⟨t, h⟩⟩, rfl⟩
  let e : Option E.τ ⊕ ν ≃ θ := Equiv.ofBijective f ⟨hfi, w596599⟩
  choose P hPb hP0 hP1 using fun l : ν => w875132 E s (w l.1) (hgen.w002935.2.2 l.1)
  let c : ν → Option E.τ → θ := fun l o => o.elim l.1 T
  have hwc : ∀ l : ν, (fun o : Option E.τ => o.elim (w l.1) E.y) = w ∘ c l := by
    intro l; funext o; cases o <;> simp [c, w421401]
  have w595624 : ∀ l, aeval (y ∘ c l) (P l) = 0 := by
    intro l
    have := w539612 (rename (c l) (P l)) (by rw [aeval_rename, ← hwc]; exact hP0 l)
    rwa [aeval_rename] at this

  have w961853 : ∀ t, v t a₀ = 0 := by
    intro t
    have := spec (X (.inr (t, a₀))) (by simp [hgen.one])
    simpa using this
  have w674706 : ∀ t t', v t (T t') = if t = t' then 1 else 0 := by
    intro t t'
    have := spec (X (.inr (t, T t')) - if t = t' then 1 else 0)
      (by split_ifs with h <;> simp [w421401, hgen.dual, h])
    split_ifs at this ⊢ with h <;> simpa [sub_eq_zero] using this
  have hchain : ∀ (l : ν) t, aeval (x ∘ c l) (pderiv none (P l)) * v t l.1 +
      aeval (x ∘ c l) (pderiv (some t) (P l)) = 0 := by
    intro l t
    have := spec (∑ o, rename (Sum.inl ∘ c l) (pderiv o (P l)) * X (.inr (t, c l o))) (by
      have h0 := w936188 (w107538 t) (w ∘ c l) (P l)
      rw [← hwc, hP0 l, map_zero] at h0
      simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine (Finset.sum_congr rfl fun o _ => ?_).trans h0.symm
      rw [hwc l]
      rfl)
    rw [map_sum, Fintype.sum_option] at this
    simp only [map_mul, aeval_rename, aeval_X, Sum.elim_inr] at this
    have w604330 : aeval (x ∘ c l) (pderiv none (P l)) * v t l.1 +
        ∑ t', aeval (x ∘ c l) (pderiv (some t') (P l)) * v t (T t') = 0 := this
    simp only [w674706, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at w604330
    exact w604330

  have hyc : ∀ l : ν, x ∘ c l = algebraMap L L' ∘ (y ∘ c l) := fun _ => rfl
  by_cases hz : ∃ l : ν, aeval (y ∘ c l) (pderiv none (P l)) = 0
  ·
    obtain ⟨l, hl⟩ := hz
    have hb : v992012 (2 * G s) (rename (c l) (pderiv none (P l))) :=
      (w951798 _ _ (2 * G s) 0 (pderiv none (P l)) 0).2.2.2.2.2.2.2.2.2.1
        ((w951798 _ θ (G s) 0 (P l) 0).2.2.2.2.2.2.2.2.1 (hPb l) none) (c l)
    have hsG : s ≤ 2 * G s := by have := hG.v269580 s; omega
    obtain ⟨H, w152520, w954584, w878389⟩ := w912555 E (2 * G s) θ w T (rename (c l) (pderiv none (P l))) hgen.free
      (fun j => w968506 hsG (hgen.w002935.2.2 j)) hb (by rw [aeval_rename, ← hwc]; exact hP1 l)
    have h1 := w878389 L' x w997362 (by rw [aeval_rename, hyc, halg, hl, map_zero])
    left
    refine ⟨H, w152520, w586498 ?_ w954584, ?_⟩
    · have h2 : 2 * G s ≤ G^[2] s := hG.v904578 (i := 1) (by simpa using (hG.w188650 s).trans' (by omega))
        (by simp)
      exact hL.le (hG.v073861 h2) (by norm_num)
    · apply hinj
      rw [map_zero, ← halg]
      exact h1
  push_neg at hz

  let φ : ν → Option E.τ → Option E.τ ⊕ ν := fun l o => o.elim (.inr l) fun t => .inl (some t)
  have w096076 : ∀ l, Function.Injective (φ l) := by
    intro l
    rintro (_ | t) (_ | t') h <;> simp [φ] at h ⊢
    exact h
  have hφa : ∀ l k, φ l k ≠ .inl none := by intro l k; cases k <;> simp [φ]
  choose ρ w490579 w521167 w787672 w207819 w891127 using fun l => hH (Option E.τ) (Option E.τ ⊕ ν) (φ l) (.inl none)
    (w096076 l) (hφa l) (G s) (P l) (hPb l)
  let x' : Option E.τ ⊕ ν → L := y ∘ f
  have w318969 : x' (.inl none) = 1 := ha₀
  have w878202 : ∀ l, x' ∘ φ l = y ∘ c l := by intro l; funext o; cases o <;> rfl
  have w401770 : ∀ l, aeval x' (ρ l) = 0 := fun l => by rw [((w891127 l) L x' w318969).1, w878202, w595624]
  have w457600 : ∀ l k, aeval x' (pderiv (φ l k) (ρ l)) = aeval (y ∘ c l) (pderiv k (P l)) := fun l k => by
    rw [((w891127 l) L x' w318969).2, w878202]
  have w416390 : ∀ i l : ν, l ≠ i → pderiv (.inr l) (ρ i) = 0 := by
    intro i l hl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    rcases w207819 i _ hm with h | ⟨k, hk⟩
    · simp at h
    · cases k with
      | none => exact hl (Sum.inr_injective hk).symm
      | some t => simp [φ] at hk
  have hd : ∀ l, aeval x' (pderiv (.inr l) (ρ l)) ≠ 0 := fun l => by
    have := w457600 l none; simp only [φ, Option.elim] at this; rw [this]; exact hz l
  let v'' : Option E.τ → Option E.τ ⊕ ν → L := fun s' => Sum.elim (fun t => if s' = t then 1 else 0)
    fun l => -aeval x' (pderiv (.inl s') (ρ l)) / aeval x' (pderiv (.inr l) (ρ l))
  have w083319 : (Matrix.of fun i j : ν => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    have : (Matrix.of fun i j : ν => aeval x' (pderiv (.inr j) (ρ i))) =
        Matrix.diagonal fun l => aeval x' (pderiv (.inr l) (ρ l)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, w416390 i j (Ne.symm hij), map_zero]
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hd l
  have htan : ∀ s' i, ∑ j, v'' s' j * aeval x' (pderiv j (ρ i)) = 0 := by
    intro s' i
    rw [Fintype.sum_sum_type]
    simp only [v'', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [w416390 i l hl, map_zero, mul_zero]) (by simp)]
    field_simp [hd i]
    ring
  have hcard : Fintype.card (Option E.τ ⊕ ν) ≤ 2 ^ G s := by
    rw [Fintype.card_congr e]
    exact hgen.w002935.2.1.trans ((hG.v269580 s).le.trans Nat.lt_two_pow_self.le)
  have w740289 : ∀ l, w313156.v721114 (fun _ : Option E.τ ⊕ ν => ()) (2 ^ G s) (ρ l) := fun l =>
    ⟨⟨_, w371354 _ (w490579 l).choose_spec⟩, (w521167 l).trans Nat.lt_two_pow_self.le,
      w787672 l⟩
  have hres := hS (finrank ℚ L) (2 ^ G s) (Option E.τ) ν Unit (fun _ => ()) ρ hcard w740289 L rfl x' v'' w401770 w083319
    (fun _ _ => rfl) htan

  have hn2 : 2 ^ G s ≤ G^[2] s := hG.w089393 (i := 1) (by simp)
  have hnd : 2 ^ G s + finrank ℚ L ≤ G^[3] s :=
    hG.v707039 hn2 (w795580.trans (hG.w016201 2 s))
  have hC : G (2 ^ G s + finrank ℚ L) ≤ G^[4] s := hG.v073861 hnd
  rcases hres with ⟨H, w152520, hHs, w708344⟩ | hbound
  ·
    obtain ⟨H', w231329, w605535, w910344⟩ := hD E.τ _ _ H w152520 (w434408 _ hHs.1.choose_spec) hHs.2.1 hHs.2.2
    left
    refine ⟨H', w231329, w586498 ?_ w605535, ?_⟩
    · have h5 : G (2 ^ G s + finrank ℚ L) + 1 ≤ G^[5] s := hG.v707039 hC (by have := hG.w877084 4 s; omega)
      have w095809 : Fintype.card E.τ + 2 ≤ G^[5] s :=
        hG.up (i := 1) (by simpa using (hG.w188650 s).trans' (by have := hgen.w002935.1; omega)) (by norm_num)
      exact hL.le (hG.v049081 h5 w095809) (by norm_num)
    · rw [← w910344]
      have hxo : (fun o : Option E.τ => o.elim 1 (y ∘ T)) = x' ∘ Sum.inl := by
        funext o
        cases o with
        | none => exact w318969.symm
        | some t => rfl
      rw [hxo]
      exact w708344
  right

  have hv1 : ∀ t p, v t (f p) = algebraMap L L' (v'' (some t) p) := by
    intro t p
    rcases p with (_ | t') | l
    · simp [f, v'', w961853]
    · simp only [f, v'', Sum.elim_inl, Option.elim, w674706, Option.some.injEq]
      split_ifs <;> simp
    · have h1 := w457600 l (some t); simp only [φ, Option.elim] at h1
      have h2 := w457600 l none; simp only [φ, Option.elim] at h2
      have hc := hchain l t
      rw [hyc l, halg, halg] at hc
      have ha : algebraMap L L' (aeval (y ∘ c l) (pderiv none (P l))) ≠ 0 :=
        (map_ne_zero (algebraMap L L')).mpr (hz l)
      simp only [f, v'', Sum.elim_inr, h1, h2, map_div₀, map_neg]
      field_simp
      linear_combination hc
  have w291978 : ∀ p, x (f p) = algebraMap L L' (v'' none p + ∑ t, y (T t) * v'' (some t) p) := by
    intro p
    rcases p with (_ | t') | l
    · simp [f, v'', hx, ha₀]
    · simp [f, v'', hx]
    · have w175219 := congrArg (aeval x') (w490579 l).choose_spec.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul, w401770 l, smul_zero] at w175219
      rw [Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_eq_single l
        (fun l' _ hl' => by rw [w416390 l l' hl', map_zero, mul_zero]) (by simp)] at w175219
      have w985536 : aeval x' (pderiv (.inl none) (ρ l)) +
          ∑ t, y (T t) * aeval x' (pderiv (.inl (some t)) (ρ l)) +
            y l.1 * aeval x' (pderiv (.inr l) (ρ l)) = 0 := by
        have := w175219; rw [w318969, one_mul] at this; exact this
      have hsum : ∑ t, y (T t) * (-aeval x' (pderiv (.inl (some t)) (ρ l)) / aeval x' (pderiv (.inr l) (ρ l))) =
          -(∑ t, y (T t) * aeval x' (pderiv (.inl (some t)) (ρ l))) / aeval x' (pderiv (.inr l) (ρ l)) := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp only [f, v'', Sum.elim_inr, hx, Function.comp_apply]
      congr 1
      rw [hsum]
      field_simp [hd l]
      linear_combination w985536

  let u : Option E.τ → θ → L := fun s' j => v'' s' (e.symm j)
  have hfe : ∀ j, f (e.symm j) = j := fun j => e.apply_symm_apply j
  have hu1 : ∀ t j, v t j = algebraMap L L' (u (some t) j) := fun t j => by
    have := hv1 t (e.symm j); rwa [hfe] at this
  have hu2 : ∀ j, x j = algebraMap L L' (u none j + ∑ t, (y ∘ T) t * u (some t) j) := fun j => by
    have := w291978 (e.symm j); rwa [hfe] at this
  let w790517 : (Option E.τ → θ) ≃
      {I : Option E.τ → Option E.τ ⊕ ν // (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} :=
    (Equiv.arrowCongr (Equiv.refl _) e.symm).trans
      (Equiv.subtypeUnivEquiv (p := fun I : Option E.τ → Option E.τ ⊕ ν =>
        (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)) fun _ => rfl).symm
  have hg : w290733 x v = algebraMap L L' ∘ ((fun I : {I : Option E.τ → Option E.τ ⊕ ν //
      (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} => (Matrix.of fun s' t => v'' s' (I.1 t)).det) ∘ w790517) := by
    funext I
    rw [w930930 x v u (y ∘ T) hu1 hu2 I]
    rfl
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hr : (finrank L L' : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := L) (M := L')).ne'
  have hrel : w439130.w611278.w274347 L (w290733 x v) = logHeight (fun I : {I : Option E.τ → Option E.τ ⊕ ν //
      (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} => (Matrix.of fun s' t => v'' s' (I.1 t)).det) := by
    rw [w439130.w611278.w274347, hg, w439130.w056416.w469177, logHeight_comp_equiv, mul_div_cancel_left₀ _ hr]
  have w514821 : ∀ b, w313156.w485692 (fun _ : Option E.τ ⊕ ν => ()) x' b = logHeight y := by
    intro b
    unfold w313156.w485692
    rw [show (fun l : {l : Option E.τ ⊕ ν // () = b} => x' l) =
      x' ∘ Equiv.subtypeUnivEquiv (p := fun l : Option E.τ ⊕ ν => () = b) (fun l => Subsingleton.elim _ _) from rfl, logHeight_comp_equiv,
      show x' = y ∘ e from rfl, logHeight_comp_equiv]
  simp only [w514821, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_unit, nsmul_eq_mul]
    at hbound
  rw [hrel]
  have hh : 0 ≤ logHeight y := logHeight_nonneg y
  have hsn : (s : ℝ) ≤ ((2 ^ G s : ℕ) : ℝ) := by
    exact_mod_cast ((hG.v269580 s).le.trans Nat.lt_two_pow_self.le)
  have hq : 1 / (((2 ^ G s : ℕ) : ℝ) + 1) * logHeight y ≤ 1 / ((s : ℝ) + 1) * logHeight y :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) hh
  have w094850 : (G (2 ^ G s + finrank ℚ L) : ℝ) ≤ G' s := by exact_mod_cast hL.le hC (by norm_num)
  push_cast at hbound hq
  nlinarith

end w439130.w611278.w960669.w774522
