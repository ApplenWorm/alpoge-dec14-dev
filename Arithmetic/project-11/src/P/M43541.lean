import P.M96004

section

noncomputable section
namespace w403962.w820376.w262670
open NumberField IsDedekindDomain w129381

namespace w166845

section w371620
variable {L : Type} [Field L] [NumberField L]

def v333875 (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem w870575 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    v333875 S (f + g) (f' + g') = v333875 S f f' + v333875 S g g' := by
  simp only [v333875, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem w182594 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    v333875 S (f - g) (f' - g') = v333875 S f f' - v333875 S g g' := by
  simp only [v333875, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem w329693 (S : Finset Nat.Primes) {ι : Type} (t : Finset ι)
    (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : v333875 S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t,
        v333875 S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [v333875]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
                          w870575, ih]

theorem w457198 (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ}
    {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : v333875 S f f' ≤ v333875 S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _))
        (Finset.sum_le_sum fun h _ => hf' h)

def w801712 (w : Nat.Primes → w759676.w897378 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
  fun q h => w759676.w397832 (w q) q (h y)

def w140339 (w : Nat.Primes → w759676.w897378 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) →
    ℝ :=
  fun q h => max (w759676.w397832 (w q) q (h y)) 0

def w349444 (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def w336732 (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem w620624 (w : Nat.Primes → w759676.w897378 L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L)
    (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (w759676.w397832 (w q) q (h y)) = 0) :
    w759676.w039379 w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      v333875 S (fun q h => φ (w759676.w397832 (w q) q (h y)))
          (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold w759676.w039379 v333875
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra w569101
  exact hq (by simp [hS q w569101])

end w371620

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def w397029 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (w779923 : Fin d → Fin s → L) (A : Fin s → Fin d)
    (W : w759676.w897378 L) (q : ℕ)
    (P : Fin d → w759676.w897378 F) : ℝ :=
  ∑ a, (w759676.w173320 (w759676.w397832 W q) (σ (A a) x₀) - w384636 W (σ (A a) x₀)
      (w759676.w481559 (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + w759676.w397832 W q (d.factorial :
        L)) + 1 else 0) -
    w759676.w397832 W q (Matrix.of fun a => w779923 (A a)).det

theorem w655974 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (w779923 : Fin d → Fin s → L) (A : Fin s → Fin d)
    {w : w759676.w897378 L}
    {q : ℕ} (hw : w759676.v367619 w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → w759676.w897378 F) :
    ∑ a, (max (w759676.w397832 w q (h (σ (A a) x₀))) 0 + w759676.w397832 w q (h
        (1 - σ (A a) x₀))) -
        ∑ a, w384636 (w075542 h w) (σ (A a) x₀) (w759676.w481559 (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + w759676.w397832 w q
            (d.factorial : L)) + 1 else 0) -
        w759676.w397832 w q (h (Matrix.of fun a => w779923 (A a)).det) ≤
      w397029 σ x₀ w779923 A (w075542 h w) q P := by
  have w351557 : ∀ y : L, max (w759676.w397832 w q (h y)) 0 + w759676.w397832 w q (h
      (1 - y)) ≤
      w759676.w173320 (w759676.w397832 (w075542 h w) q) y := by
    intro y
    have := w886877 (w248767 h hw) y
    rwa [w797699, w797699] at this
  have hsum : ∑ a, (max (w759676.w397832 w q (h (σ (A a) x₀))) 0 +
      w759676.w397832 w q (h (1 - σ (A a) x₀))) -
      ∑ a, w384636 (w075542 h w) (σ (A a) x₀) (w759676.w481559 (P (A a)) (q : F)).toNat ≤
      ∑ a, (w759676.w173320 (w759676.w397832 (w075542 h w) q) (σ (A a) x₀) -
        w384636 (w075542 h w) (σ (A a) x₀) (w759676.w481559 (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [w351557 (σ (A a) x₀)]
  unfold w397029
  simp only [w797699, map_natCast]
  linarith

def w708156 (x : Fin d → L) (w779923 : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, w759676.w173320 (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
    (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => w779923 (A a)).det‖

theorem w556692 (x : Fin d → L) (w779923 : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ)
    (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ
            (h (Matrix.of fun a => w779923 (A a)).det)‖ ≤
      w708156 x w779923 A (τ.comp (h : L →+* L)) := by
  have w351557 : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ
      (h (1 - x (A a)))‖ - Real.log 2 ≤ w759676.w173320
          (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖)
          (x (A a)) :=
    fun a => w538752 (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w351557 a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
  unfold w708156
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => w779923 (A a)).det‖ =
      ‖τ (h (Matrix.of fun a => w779923 (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem w470110 (τ : F →ₐ[ℚ] L) {P : w759676.w897378 F} {W : w759676.w897378 L}
    (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    w384636 W (τ x₀) (w759676.w481559 P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
          1 then 1 - 1 / (w759676.w481559 P (q : F) : ℝ) else 1 := by
  have e1 := w078073 hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact w078073 hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((w759676.w481559 P (q : F)).toNat : ℕ) : ℝ) = (w759676.w481559 P (q : F)
      : ℝ) := by
    have h0 : ((w759676.w481559 P (q : F)).toNat : ℤ) = w759676.w481559 P (q : F) :=
      Int.toNat_of_nonneg (w866371 (w431697 P q))
    exact_mod_cast h0
  unfold w384636
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem w434537 (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w220495 : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have w463900 := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have w024174 : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) w463900
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G :=
          mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log
              (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have w725415 : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const,
        nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) *
        (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum w220495
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S,
        (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end w166845

open w166845 in
theorem w754354 : w759676.w685062 := by
  intro w806241 hFI hIP w420806 w274997 w261986 w528673 w184933 w180920 L F _ _ _ _ _ d s σ x₀ ζ w779923 A hd hgen w557112
  classical
  have w110546 : 0 < d := hd ▸ Module.finrank_pos
  have w382075 : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ w989292 (σ ⟨0, w110546⟩)
  have w967377 : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast w110546.trans_le w382075
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, w110546⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, w110546⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => w141057 (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    w171239 ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔
      (w075542 h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, w951868]
    rfl
  choose H w878389 w954584 using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    w157998 w806241 hFI hIP w420806 w274997 σ x₀ ζ w779923 A hgen w557112 w382075 (w248767 h (hw₀ q)) (P q h)
        (hPc q h)
  choose w814347 _ w113067 using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => w397029 σ x₀ w779923 A (w075542 h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose w573637 w922118 w862805 using fun h : L ≃ₐ[ℚ] L =>
    w332320 w274997 ζ (fun i => σ i x₀) w779923 A hgen.ne w557112 (τ₀.comp (h : L →+* L))
  obtain ⟨w215296, -, w553615⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => w708156 (fun i => σ i x₀) w779923 A (τ₀.comp (h : L →+* L)))
        Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → w759676.v719381 d | w759676.v882934 ζ
      (fun i => σ i x₀) w779923 J ≠ 0},
      w741050 (w759676.v882934 ζ (fun i => σ i x₀) w779923 J)) ∪
      (⋃ b ∈ {b : w759676.v719381 d | b.v929462 ζ (fun i => σ i x₀) ≠ 0},
      w741050 (b.v929462 ζ (fun i => σ i x₀))) ∪
      (w741050 (Matrix.of fun a => w779923 (A a)).det ∪ w741050 ((d.factorial : ℕ) : L)) ∪ ⋃ i,
      (w741050 (σ i x₀) ∪ w741050 (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J w513829 => w406155 w513829).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => w406155 hb)).union
      ((w406155 w557112).union (w406155 hfac))).union
      (Set.finite_iUnion fun i => (w406155 (hgen.ne i).1).union
          (w406155 (hsub i)))
  set S := hfin.toFinset with hS
  have w159584 : ∀ q ∉ S, ∀ J, w759676.v882934 ζ (fun i => σ i x₀) w779923 J ≠ 0 →
      q ∉ w741050 (w759676.v882934 ζ (fun i => σ i x₀) w779923 J) :=
    fun q hq J w513829 hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) w513829 hb)))))
  have w773264 : ∀ q ∉ S, ∀ b : w759676.v719381 d, b.v929462 ζ (fun i => σ i x₀) ≠ 0 →
      q ∉ w741050 (b.v929462 ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have w260458 : ∀ q ∉ S, q ∉ w741050 (Matrix.of fun a => w779923 (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have w237351 : ∀ q ∉ S, q ∉ w741050 ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have w268958 : ∀ q ∉ S, ∀ i, q ∉ w741050 (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have w222756 : ∀ q ∉ S, ∀ i, q ∉ w741050 (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have w579418 : ∀ y : L, (∀ q ∉ S, q ∉ w741050 y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L,
      w759676.w397832 (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← w797699]
    exact w336938 (w248767 h (hw₀ q)) (hy q hq)
  refine ⟨fun q => w075542 (w814347 q) (w₀ q), fun q => H q (w814347 q), τ₀.comp (w215296 : L →+* L),
    w573637 w215296, fun q => ⟨w248767 _ (hw₀ q), w878389 q (w814347 q)⟩, (w922118 w215296).1,
    (w922118 w215296).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-w759676.w397832 (w075542 (w814347 q) (w₀ q)) q (w759676.v882934 ζ
          (fun i => σ i x₀) w779923 (H q (w814347 q))) -
        w759676.w401505 ζ
            (fun i => σ i x₀) (w075542 (w814347 q) (w₀ q)) (H q (w814347 q))) * Real.log
            (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra w569101
    apply hq
    have w513829 := (w878389 q (w814347 q)).1
    have hO := w248767 (w814347 q) (hw₀ q)
    have h1 := w336938 hO (w159584 q w569101 _ w513829)
    have h2 : w759676.w401505 ζ
        (fun i => σ i x₀) (w075542 (w814347 q) (w₀ q)) (H q (w814347 q)) = 0 := by
      unfold w759676.w401505
      have w264725 : ∀ a, (w075542 (w814347 q) (w₀ q)).valuation L
          ((H q (w814347 q) a).v929462 ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra w573381
          exact w773264 q w569101 _ (w628912 w513829 a) ⟨_, hO, w573381⟩
      simp only [w264725, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have w439582 : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have w586911 : v333875 S (fun q h => w397029 σ x₀ w779923 A (w075542 h (w₀ q)) q (P q h))
      (fun h => w708156 (fun i => σ i x₀) w779923 A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-w759676.w397832 (w075542 (w814347 q) (w₀ q)) q
        (w759676.v882934 ζ (fun i => σ i x₀) w779923 (H q (w814347 q))) -
        w759676.w401505 ζ
            (fun i => σ i x₀) (w075542 (w814347 q) (w₀ q)) (H q (w814347 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (w215296 : L →+* L))
            (w759676.v882934 ζ (fun i => σ i x₀) w779923 (w573637 w215296))‖) := by
    unfold v333875
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, w397029 σ x₀ w779923 A (w075542 h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * w397029 σ x₀ w779923 A (w075542 (w814347 q) (w₀ q)) q
              (P q (w814347 q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, w397029 σ x₀ w779923 A (w075542 (w814347 q) (w₀ q)) q
              (P q (w814347 q)) :=
              Finset.sum_le_sum fun h _ => w113067 q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have w463900 := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * w397029 σ x₀ w779923 A (w075542 (w814347 q) (w₀ q)) q
            (P q (w814347 q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 w463900
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w954584 q (w814347 q)) w463900) w967377.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, w708156 (fun i => σ i x₀) w779923 A (τ₀.comp (w215296 : L →+* L)) :=
            Finset.sum_le_sum fun h _ => w553615 h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * w708156 (fun i => σ i x₀) w779923 A
            (τ₀.comp (w215296 : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (w862805 w215296) w967377.le
  have w651658 : v333875 S ((∑ a, (w140339 w₀ (σ (A a) x₀) + w801712 w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        w384636 (w075542 h (w₀ q)) (σ (A a) x₀) (w759676.w481559 (P q h (A a)) ((q : ℕ) :
            F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + w759676.w397832 (w₀ q) q (d.factorial : L)) + 1 else 0) -
      w801712 w₀ (Matrix.of fun a => w779923 (A a)).det)
      ((∑ a, (w336732 τ₀ (σ (A a) x₀) + w349444 τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - w349444 τ₀
      (Matrix.of fun a => w779923 (A a)).det) ≤
          v333875 S (fun q h => w397029 σ x₀ w779923 A (w075542 h (w₀ q)) q (P q h))
        (fun h => w708156 (fun i => σ i x₀) w779923 A (τ₀.comp (h : L →+* L))) := by
    refine w457198 S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, w140339, w801712]
      exact w655974 σ x₀ w779923 A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, w336732, w349444,
        Finset.sum_const_zero, sub_zero]
      exact w556692 (fun i => σ i x₀) w779923 A τ₀ h
  rw [w182594, w182594, w182594, w329693, w329693] at w651658
  simp only [w870575] at w651658
  have w400209 : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * w351061.ht x₀ ≤
      v333875 S (w140339 w₀ (σ (A a) x₀)) (w336732 τ₀ (σ (A a) x₀)) := by
    intro a
    have e := w620624 w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [w579418 _ (fun q hq => w268958 q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * w759676.w039379 w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (w184933 w528673 L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) w967377.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have w238992 : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ w741050 y) →
      v333875 S (w801712 w₀ y) (w349444 τ₀ y) = 0 := by
    intro y hy hyS
    have e := w620624 w₀ τ₀ id y S (fun q hq h => by simp [w579418 _ hyS q hq h])
    rw [w261986 L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have w303042 : ∀ a, v333875 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      w384636 (w075542 h (w₀ q)) (σ (A a) x₀) (w759676.w481559 (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ Nat.card (L ≃ₐ[ℚ] L) * (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := w180920 w528673 L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1
        (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ w967377, hd] at e
    have he : v333875 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        w384636 (w075542 h (w₀ q)) (σ (A a) x₀) (w759676.w481559 (P q h (A a)) ((q : ℕ) :
            F)).toNat)
        (fun _ => 0) = ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L,
          (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) =
              1 then 1 - 1 / (w759676.w481559 (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) *
                  Real.log (q : ℕ) := by
      unfold v333875
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [w470110 (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have w952848 : ∑ q ∈ S, w759676.w397832 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) =
      Real.log (d.factorial : ℝ) := by
    have e := w238992 _ hfac w237351
    unfold v333875 w801712 w349444 at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        w439582] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (∑ q ∈ S, w759676.w397832 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) - Real.log
            (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left w967377.ne']
  have w565682 : v333875 S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + w759676.w397832 (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 *
          s * Real.log 2) := by
    have hc := w434537 S (Nat.card (L ≃ₐ[ℚ] L)) s
        (fun q => w759676.w397832 (w₀ q) q (d.factorial : L))
      (fun q => w875692 (hw₀ q) (w431697 _ _))
    rw [w952848] at hc
    unfold v333875
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w439582]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ w967377.le
    linarith
  have w518107 : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * w351061.ht x₀) ≤ ∑ a : Fin s,
      (v333875 S (w140339 w₀ (σ (A a) x₀)) (w336732 τ₀ (σ (A a) x₀)) +
        v333875 S (w801712 w₀ (1 - σ (A a) x₀)) (w349444 τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (w400209 a).trans_eq (add_zero _).symm |>.trans_eq
          (congrArg _ (w238992 _ (hsub (A a)) fun q hq => w222756 q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have w116710 : ∑ a : Fin s, v333875 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      w384636 (w075542 h (w₀ q)) (σ (A a) x₀) (w759676.w481559 (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ s * (Nat.card (L ≃ₐ[ℚ] L) *
          (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w303042 a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have w370334 := w238992 _ w557112 w260458
  have w137697 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
      (s * (w351061.ht x₀ - (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
          (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-w759676.w397832 (w075542 (w814347 q) (w₀ q)) q
        (w759676.v882934 ζ (fun i => σ i x₀) w779923 (H q (w814347 q))) -
        w759676.w401505 ζ
            (fun i => σ i x₀) (w075542 (w814347 q) (w₀ q)) (H q (w814347 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (w215296 : L →+* L))
            (w759676.v882934 ζ (fun i => σ i x₀) w779923 (w573637 w215296))‖) := by
    have w633072 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (s * (w351061.ht x₀ - (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
            (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * w351061.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [w633072]
    refine le_trans ?_ (w651658.trans w586911)
    rw [w370334, sub_zero]
    exact sub_le_sub (sub_le_sub w518107 w116710) w565682
  have w471838 := le_of_mul_le_mul_left w137697 w967377
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have w875819 : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := w967377.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤
        (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have w731638 := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have w969539 := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have w120277 := mul_le_mul_of_nonneg_left w667311 hsn
    nlinarith
  have w059392 : (s : ℝ) * (w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (w351061.ht x₀ - (w351061.w647290 x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [w059392]
  linarith

end w403962.w820376.w262670
