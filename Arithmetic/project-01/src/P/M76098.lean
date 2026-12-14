import P.M09418
set_option autoImplicit false

namespace w740347.w761908
open MvPolynomial IntermediateField w955610 w955610.w496948
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

structure w310941 (T : Set (k →+* k)) {M : ℕ} (δ n : ℕ) (F : Fin (M + 1) → w387038 M k) (Y : Set (Fin (M + 1) → k)) where
  (N r : ℕ)
  I : Ideal (w387038 N k)
  G : Fin (N + 1) → w387038 N k
  Γ : Ideal (MvPolynomial (Fin (M + 1) ⊕ Fin (N + 1)) k)
  prime : I.IsPrime
  hom : Hom I
  w882434 : ∀ j, (G j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ G P ∈ I
  nd : ∀ z : Fin (N + 1) → k, I ≤ w001567 k z → v987712 G z = 0 → z = 0
  dim : Algebra.trdeg k (w387038 N k ⧸ I) = n
  lin : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0
  w619158 : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (N + 1) → L), w001567 k x = I → ∀ a ∈ adjoin k (Set.range x),
    (∀ O : ValuationSubring L, Over k O → O.valuation a ≤ w874281 O x) → a ∈ Submodule.span k (Set.range x)
  step : ∀ (v : Fin (M + 1) → k) z, Γ ≤ w001567 k (Sum.elim v z) → Γ ≤ w001567 k (Sum.elim (v987712 F v) (v987712 G z))
  scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → Γ ≤ w001567 k (Sum.elim v z) → Γ ≤ w001567 k (Sum.elim (c • v) (c ^ r • z))
  fin : ∀ v : Fin (M + 1) → k, {z | Γ ≤ w001567 k (Sum.elim v z)}.Finite
  dense : ∀ P ∉ I, ∃ p ∈ Y, ∃ z, Γ ≤ w001567 k (Sum.elim p z) ∧ I ≤ w001567 k z ∧ (∀ τ ∈ T, ∀ j, τ (z j) = z j) ∧ aeval z P ≠ 0
  twist : ∀ τ ∈ T, ∀ j l, MvPolynomial.map τ (G j) * G l - MvPolynomial.map τ (G l) * G j ∈ I

theorem w511153 [IsAlgClosed k] [CharZero k] (T : Set (k →+* k)) {M δ n : ℕ} {F : Fin (M + 1) → w387038 M k} {Y : Set (Fin (M + 1) → k)}
    {x : Fin (M + 1) → L} (hδ : δ ≠ 0) (h : Top k x) (hh : Hom (w001567 k x)) {l : Fin (M + 1)} (hl : x l ≠ 0)
    (hF : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ w001567 k x, bind₁ F P ∈ w001567 k x)
    (nd : ∀ v : Fin (M + 1) → k, w001567 k x ≤ w001567 k v → v987712 F v = 0 → v = 0) (dim : Algebra.trdeg k (w387038 M k ⧸ w001567 k x) = n)
    (hY : ∀ p ∈ Y, w001567 k x ≤ w001567 k p) (hd : ∀ G ∉ w001567 k x, ∃ p ∈ Y, aeval p G ≠ 0)
    (hT : ∀ p ∈ Y, ∀ τ ∈ T, (∀ i, τ (p i) = p i) ∧ ∃ c : k, c ≠ 0 ∧ ∀ i, τ (c * v987712 F p i) = c * v987712 F p i) :
    Nonempty (w310941 T δ n F Y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hδ
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  obtain ⟨φ, hφ⟩ := h.w836074 (y := v987712 F x) (w770325 (fun i => IsIntegral.of_pow m.succ_pos (w553843 (v798554 hh hx hF nd i)))
    (fun P hP => (aeval_bind₁ x F P).symm.trans (maps P hP)) dim)
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite k (B k x (r + 1)) := Module.Finite.iff_fg.2 (hr _).1
  obtain ⟨N, β, q, hq⟩ := h.v761929 hY hd (B k x (r + 1))
  haveI : Nontrivial (B k x (r + 1)) := ⟨⟨⟨_, w738391 l _⟩, 0, fun e => pow_ne_zero _ hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, w784294⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have hw : ∀ j, w j ∈ B k x (r + 1) := fun j => w784294 ▸ (β j).2
  have sp : B k x (r + 1) ≤ Submodule.span k (Set.range w) := by
    rw [w784294, show (Set.range fun j => (β j : L)) = (B k x (r + 1)).subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent k w := w784294 ▸ β.linearIndependent.map' (B k x (r + 1)).subtype (Submodule.ker_subtype _)
  choose G hG w659517 using fun j => w382262 (fun j hj => (hr j).2 (Nat.le_of_succ_le hj)) sp m (mul_comm (m + 1) (r + 1) ▸
    w503114 (w := fun i => φ.toRingHom (x i)) (fun i O hO => by
      rw [show φ.toRingHom (x i) = _ from hφ i]; exact w115512 O hO x (hF i))
      (w432120 φ.toRingHom (fun c => ⟨c, φ.commutes c⟩) hx (hw j)))
  replace w659517 : ∀ j, φ (w j) = v987712 G w j := fun j => (w659517 j).symm
  have hs : ∀ c : k, c ≠ 0 → ∃ s : L →ₐ[k] L, (∀ i, s (x i) = algebraMap k L c * x i) ∧
      ∀ j, s (w j) = algebraMap k L (c ^ (r + 1)) * w j := fun c hc => by
    obtain ⟨s, hs⟩ := h.v563462 hh hc
    exact ⟨s, hs, fun j => by rw [map_pow]; exact h.w218523 hh hl s ((map_ne_zero _).2 hc) hs (hw j)⟩
  have w674330 : ∀ i, IsIntegral (Algebra.adjoin k (Set.range w)) (x i) := fun i =>
    IsIntegral.of_pow r.succ_pos (w245212 (Algebra.span_le_adjoin k _ (sp (w738391 i _))))
  have step : ∀ (v : Fin (M + 1) → k) z, w001567 k (Sum.elim x w) ≤ w001567 k (Sum.elim v z) →
      w001567 k (Sum.elim x w) ≤ w001567 k (Sum.elim (v987712 F v) (v987712 G z)) := fun v z w573381 => by
    convert w462897 w573381 φ (Sum.elim (fun i => rename Sum.inl (F i)) fun j => rename Sum.inr (G j)) (by
      rintro (i | j) <;> simp [aeval_rename, v987712, hφ, w659517]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, v987712, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → w001567 k (Sum.elim x w) ≤ w001567 k (Sum.elim v z) →
      w001567 k (Sum.elim x w) ≤ w001567 k (Sum.elim (c • v) (c ^ (r + 1) • z)) := fun v z c hc w573381 => by
    obtain ⟨s, s1, s2⟩ := hs c hc
    convert w462897 w573381 s (Sum.elim (fun i => C c * X (.inl i)) fun j => C (c ^ (r + 1)) * X (.inr j)) (by
      rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := v288850 fun j => w553843 (hw j)
  have hψ : ∀ τ ∈ T, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ P)) ∧ ∀ j, ψ (w j) = w j := fun τ hτ => by
    have e : ∀ p ∈ Y, ∀ P, aeval p (MvPolynomial.map τ P) = 0 ↔ aeval p P = 0 := fun p hp P => by
      rw [← w144029 τ τ (fun _ => rfl) (hT p hp τ hτ).1, map_eq_zero]
    obtain ⟨ψ, hψ⟩ := h.lift ((aeval x : w387038 M k →ₐ[k] L).toRingHom.comp (MvPolynomial.map τ)) fun P =>
      ⟨fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd P b; exact c ((e p hp P).1 (hY p hp a)),
        fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd _ b; exact c ((e p hp P).2 (hY p hp a))⟩
    refine ⟨ψ, hψ, fun j => ?_⟩
    have a1 : (fun i => ψ (x i)) = x := funext fun i => by simpa using hψ (X i)
    have a2 : ψ (w j) ∈ B k x (r + 1) := by
      have := w432120 ψ (fun c => ⟨τ c, by simpa using hψ (C c)⟩) hx (hw j)
      rwa [a1] at this
    subst w784294
    refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2⟩) (y := β j) fun i => ?_)
    refine (w731348 (hY _ (hq i).1) ((hq i).2 ⟨_, a2⟩) (w201548 τ ψ hψ (hT _ (hq i).1 τ hτ).1 ((hq i).2 (β j)))).trans ?_
    rw [β.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨⟨N, r + 1, w001567 k w, G, w001567 k (Sum.elim x w), RingHom.ker_isPrime _, fun P hP j => w025971 (fun c hc => ?_) j, hG,
    fun P hP => ?_, fun z hz h0 => ?_, (le_antisymm (w781881 fun j => w553843 (hw j)) (w781881 w674330)).trans dim, fun P hP h1 => ?_,
    fun L' _ _ y hy a ha hO => ?_, step, scale, fin, fun P hP => ?_, fun τ hτ j j' => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    obtain ⟨s, -, h⟩ := hs c fun h => hc (by simp [h])
    rw [← funext h, ← comp_aeval_apply, show aeval w P = 0 from hP, map_zero]
  · rw [w780236, aeval_bind₁, show (fun i => aeval w (G i)) = fun i => φ (w i) from (funext w659517).symm, ← comp_aeval_apply,
      w780236.1 hP, map_zero]
  · obtain ⟨u, u1, rfl⟩ := w185338 (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [w674330 i, w245212 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := w780236.1 (u1 (x := rename Sum.inl P) (w780236.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (w738391 i _))
        have := w780236.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i) ^ (r + 1)) (w780236.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : k)).infinite_compl.image (smul_left_injective k a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    have := scale _ _ c (fun h => hc (by simp [h])) u1
    rwa [a2, smul_zero] at this
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [w780236] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (w432227 (k := k) (x := y)).w836074 (y := w) (hy.symm.trans w628611.symm)
    have a0 : up k y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have a1 := w432120 ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) a0 (w162255 (adjoin k (Set.range y)).val a0
      (s := ⟨a, ha⟩) (j := 1) fun O h => by rw [pow_one]; exact hO O h)
    rw [show (fun i => ρ.toRingHom (up k y i)) = w from funext hρ] at a1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (mul_one (r + 1) ▸ w503114 hw a1))
    have a2 : ∑ j, c j • up k y j = ⟨a, ha⟩ := ρ.toRingHom.injective (by
      rw [← hc]; show ρ _ = _; simp [hρ])
    refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, ?_⟩
    have := congrArg (adjoin k (Set.range y)).val a2
    simp only [map_sum, map_smul] at this
    exact this
  · obtain ⟨p, hp, z, a1, a2⟩ := h.w126450 hY hd w (b := aeval w P) hP
    refine ⟨p, hp, z, w334399 (hY p hp) (by rintro (i | j); exacts [w284150 i, a1 j]), w334399 (hY p hp) a1, fun τ hτ j => ?_,
      a2 _ (w601054 a1 P)⟩
    obtain ⟨ψ, w747348, w583709⟩ := hψ τ hτ
    exact w731348 (hY p hp) (w583709 j ▸ w201548 τ ψ w747348 (hT p hp τ hτ).1 (a1 j)) (a1 j)
  · obtain ⟨ψ, w747348, w583709⟩ := hψ τ hτ
    have w462446 : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c) := fun c => by simpa using w747348 (C c)
    have w810668 : ∀ i, ψ (x i) = x i := fun i => by simpa using w747348 (X i)
    have w623347 : ψ (φ (w j / w j')) = φ (ψ (w j / w j')) := w390879 (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
      (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, w462446, φ.commutes]) (fun i i' => by
        show ψ (φ _) = φ (ψ _)
        by_cases h0 : x i' = 0
        · simp [h0]
        have c1 := (map_ne_zero φ).2 h0
        have c2 : MvPolynomial.map τ (F i) * F i' - MvPolynomial.map τ (F i') * F i ∈ w001567 k x := by_contra fun e => by
          obtain ⟨p, hp, d⟩ := hd _ e
          obtain ⟨d1, c, d2, d3⟩ := hT p hp τ hτ
          refine d (mul_left_cancel₀ ((map_ne_zero τ).2 d2) ?_)
          have w485701 := d3 i
          have w531433 := d3 i'
          simp only [map_sub, map_mul, ← w144029 τ τ (fun _ => rfl) d1, v987712] at w485701 w531433 ⊢
          linear_combination aeval p (F i') * w485701 - aeval p (F i) * w531433
        rw [w780236, map_sub, map_mul, map_mul, ← w747348, ← w747348, sub_eq_zero] at c2
        rw [map_div₀, map_div₀, map_div₀, w810668, w810668, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, hφ, hφ]
        exact c2.trans (mul_comm _ _)) _ (h.w552181 hh hl (hw j) (hw j'))
    have c1 := (map_ne_zero φ).2 (li.ne_zero j')
    rw [map_div₀, map_div₀, map_div₀, w583709, w583709, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, w659517, w659517] at w623347
    rw [w780236, map_sub, map_mul, map_mul, ← w144029 τ ψ w462446 w583709, ← w144029 τ ψ w462446 w583709, sub_eq_zero]
    exact w623347.trans (mul_comm _ _)

end
end w740347.w761908
