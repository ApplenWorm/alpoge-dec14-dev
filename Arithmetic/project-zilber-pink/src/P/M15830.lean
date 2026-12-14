import P.M21738

set_option autoImplicit false

noncomputable section
namespace w228282.B
open Matrix Complex w810138

variable {g r : ℕ}

theorem w689224 (x y : w613553 g → ℝ) : x ⬝ᵥ J (Fin g) ℝ *ᵥ y = -(y ⬝ᵥ J (Fin g) ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem w052358 (B : w772616 g r ℝ) (m : Fin r → ℝ) (w : w613553 g → ℝ) : m ⬝ᵥ Bᵀ *ᵥ w = B *ᵥ m ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem w288363 (B V : w772616 g r ℝ) (m : Fin r → ℝ) :
    m ⬝ᵥ w601501 B V *ᵥ m = -2 * (B *ᵥ m ⬝ᵥ J (Fin g) ℝ *ᵥ V *ᵥ m) := by
  rw [w601501, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w052358, w052358,
    w689224 (V *ᵥ m)]
  ring

theorem w013836 (b : w772616 g r ℚ) (c : w599178 r ℚ) (y : w613553 (g + r) → ℚ) :
    w351761 (v453658 1 b c *ᵥ y) = w351761 y - b *ᵥ v817012 y ∧ v817012 (v453658 1 b c *ᵥ y) = v817012 y ∧ w128421 (v453658 1 b c *ᵥ y) =
      w128421 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ w351761 y - c *ᵥ v817012 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ v817012 y := by
  have e0 : y ∘ w694113 g r = Sum.elim (w351761 y) (Sum.elim (w128421 y) (-v817012 y)) := by
    funext k
    rcases k with i | j | j
    exacts [rfl, rfl, (neg_neg _).symm]
  have e : (v453658 1 b c *ᵥ y) ∘ w694113 g r = Sum.elim (w351761 y - b *ᵥ v817012 y) (Sum.elim (w128421 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ w351761 y -
      c *ᵥ v817012 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ v817012 y) (-v817012 y)) := by
    rw [v453658, w683382, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, e0, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      fromCols_mulVec_sumElim, fromRows_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.mul_one, one_mulVec, zero_mulVec, zero_add, mulVec_neg, neg_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec]
    funext k
    rcases k with i | j | j
    · simp [sub_eq_add_neg]
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
    · simp
  exact ⟨funext fun i => congrFun e (.inl i), funext fun j => neg_eq_iff_eq_neg.2 (congrFun e (.inr (.inr j))),
    funext fun j => congrFun e (.inr (.inl j))⟩

theorem w670822 : toR (1 : v460876 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem w058779 (h2 : v972529) (h3 : w907858) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (y : w613553 (g + r) → ℚ) (b : w772616 g r ℚ)
    (c : w599178 r ℚ) (hc : c.IsSymm) (hb : ∀ p q : w772616 g r ℝ, (w601501 p q).IsSymm) :
    v956908 (w913766 (v453658 1 b c) T) (v453658 1 b c *ᵥ y) = v956908 T y := by
  obtain ⟨a1, a2, -⟩ := (h3 g r).1 T hT
  have a3 := ((h3 g r).2.1 (v918804 T) hT.2 (w340883 T) _ a2).2.2.2.2 1 (one_mem _) b c hc
  rw [a1, ((h2 g).2.2.1 _).1, w670822, Matrix.one_mul] at a3
  have w169351 : ∀ a b c : ℂ, ex a * b * ex c = ex (a + c) * b := fun a b c => by rw [w958366, mul_right_comm]
  obtain ⟨w747348, w583709, w462446, w810668, -⟩ := (h3 g r).2.1 (v918804 T) hT.2 (w340883 T + w343542 b)
    (w833695 T + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w340883 T)))
    (a2.add (IsSymm.map (A := w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w340883 T)) ((hc.map _).add ((hb _ _).smul _)) ofReal))
  obtain ⟨g1, g2, w731638⟩ := w013836 b c y
  have w513829 : w343542 (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [w343542, J, one_apply, apply_ite]
  have w087246 : w827376 (w351761 y - b *ᵥ v817012 y) = w827376 (w351761 y) - w343542 b *ᵥ w827376 (v817012 y) := by
    rw [← w717227]; funext i; simp [w827376]
  have w358612 : w827376 (w128421 y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ w351761 y - c *ᵥ v817012 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ v817012 y) =
      w827376 (w128421 y) - (w343542 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ w827376 (w351761 y) - w343542 c *ᵥ w827376 (v817012 y) +
        (2 : ℝ)⁻¹ • (w343542 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ w343542 b *ᵥ w827376 (v817012 y) := by
    rw [← w513829, show (w343542 b)ᵀ = w343542 bᵀ from rfl]
    simp only [← w717227]
    funext i; simp only [w827376, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [a3, w924391 w747348, w583709, w462446, w810668, w924391 hT, g1, g2, w731638, w087246, w358612, v269580, v269580, add_mulVec, sub_add_add_cancel, w169351, w169351]
  generalize w827376 (w351761 y) = x
  generalize w827376 (v817012 y) = m
  generalize w827376 (w128421 y) = β
  refine congrArg (ex · * _) ?_
  have k : -((x - w343542 b *ᵥ m) ⬝ᵥ J (Fin g) ℝ *ᵥ (w340883 T *ᵥ m + w343542 b *ᵥ m)) +
      (m ⬝ᵥ (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w340883 T)) *ᵥ m + m ⬝ᵥ (β - (w343542 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ x - w343542 c *ᵥ m +
        (2 : ℝ)⁻¹ • (w343542 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ w343542 b *ᵥ m)) = -(x ⬝ᵥ J (Fin g) ℝ *ᵥ w340883 T *ᵥ m) + m ⬝ᵥ β := by
    simp only [add_mulVec, smul_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      w288363, w052358, smul_eq_mul]
    linarith [w689224 (w343542 b *ᵥ m) x, w689224 (w343542 b *ᵥ m) (w343542 b *ᵥ m)]
  have k' := congrArg ofReal k
  rw [ofReal_add, ofReal_add, ofReal_add, ofReal_neg, ofReal_neg, w389724 m, w389724 m, w389724 m, w948258] at k'
  rw [add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
  linear_combination (1 / 2 : ℂ) * k'

def w641847 {M : ℕ} (k : w247873 g r M) : w613553 (g + r) → ℚ := Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j => -v821038 k.1 j)

theorem w526797 {M : ℕ} (T : w300491 (g + r)) (k : w247873 g r M) : co M T k = v956908 T (w641847 k) := by
  rw [co, w641847]
  congr 3
  funext j
  refine Fin.addCases (fun i => by simp) (fun i => ?_) j
  rcases k with ⟨_ | p, c⟩
  · simp [v821038]
  · simp only [Fin.addCases_right, v821038, Option.elim]; split_ifs <;> simp

theorem w534718 {M : ℕ} (k : w247873 g r M) : w827376 (w351761 (w641847 k)) = (fun i => ((k.2 i : ℕ) : ℝ) / M) ∧ v817012 (w641847 k) = v821038 k.1 ∧
    v054026 (w827376 (w128421 (w641847 k))) = 0 := by
  refine ⟨funext ?_, funext fun j => by simp [v817012, w641847], funext fun j => by simp [v054026, w827376, w128421, w641847]⟩
  rintro (i | i)
  · show ((w641847 k (.inl (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [w641847]
  · show ((w641847 k (.inr (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [w641847]

theorem w210605 {M : ℕ} {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (k : w247873 g r M) : co M T k =
    v892529 M (v918804 T) (w340883 T *ᵥ w827376 (v821038 k.1)) k.2 * ex (v054026 (w827376 (v821038 k.1)) ⬝ᵥ w833695 T *ᵥ v054026 (w827376 (v821038 k.1)) / 2) := by
  rw [w526797, w924391 hT, (w534718 k).1, (w534718 k).2.1, (w534718 k).2.2, add_zero]; rfl

theorem w912148 {M : ℕ} {T : w300491 (g + r)} (hT : T.IsSymm) (k : w247873 g r M) : co M T k =
    w326395 (v918804 T) (fun i => ((k.2 i : ℕ) : ℝ) / M) (w476996 T *ᵥ v054026 (w827376 (v821038 k.1))) *
      ex (v054026 (w827376 (v821038 k.1)) ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ v054026 (w827376 (v821038 k.1)) / 2) := by
  rw [w526797, w171396, tsum_congr (w494401 hT _), tsum_mul_right, (w534718 k).1, (w534718 k).2.1,
    (w534718 k).2.2, add_zero]; rfl

theorem w570778 {M : ℕ} (τ : w300491 g) (c : w529675 g M) : w814753 M τ c = w309952 τ fun i => ((c i : ℕ) : ℝ) / M := by
  rw [w814753, w994896.w416130, w814843]
  congr 1
  funext i; simp

theorem w682366 {M : ℕ} (τ : w300491 g) : v892529 M τ 0 = w814753 M τ := funext fun c => by
  rw [v892529, v269580, w570778, add_zero]; simp [w287139]

theorem w521492 {M : ℕ} {T : w300491 (g + r)} (hT : T.IsSymm) (c : w529675 g M) : co M T (none, c) = w814753 M (v918804 T) c := by
  have : v054026 (w827376 (v821038 (none : w570889 r))) = 0 := funext fun j => by simp [v054026, w827376, v821038]
  rw [w912148 hT, this, mulVec_zero, zero_dotProduct, zero_div, w287139, mul_one, w570778, w410411]

section Prod
variable {g₁ r₁ : ℕ}

theorem w636874 {s : w300491 (g₁ + r₁)} {T : w300491 (g + r)} (hs : s ∈ w982834 g₁ r₁) (hT : T ∈ w982834 g r)
    (y : w613553 ((g₁ + g) + (r₁ + r)) → ℚ) : v956908 (w228578 s T) y =
      v956908 s (y ∘ Sum.map (w573246 g₁ r₁ g r ∘ .inl) (w573246 g₁ r₁ g r ∘ .inl)) *
        v956908 T (y ∘ Sum.map (w573246 g₁ r₁ g r ∘ .inr) (w573246 g₁ r₁ g r ∘ .inr)) := by
  rw [w171396, w171396, w171396, tsum_mul_tsum_of_summable_norm (w535391 hs _) (w535391 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have d : ∀ {R : Type} [CommRing R] (u v : Fin ((g₁ + g) + (r₁ + r)) → R), u ⬝ᵥ v =
      (u ∘ w573246 g₁ r₁ g r ∘ .inl) ⬝ᵥ (v ∘ w573246 g₁ r₁ g r ∘ .inl) +
        (u ∘ w573246 g₁ r₁ g r ∘ .inr) ⬝ᵥ (v ∘ w573246 g₁ r₁ g r ∘ .inr) := fun u v =>
    ((w573246 g₁ r₁ g r).sum_comp fun k => u k * v k).symm.trans (Fintype.sum_sum_type _)
  have u1 : w916375 y (Fin.appendEquiv g₁ g n) ∘ w573246 g₁ r₁ g r ∘ .inl =
      w916375 (y ∘ Sum.map (w573246 g₁ r₁ g r ∘ .inl) (w573246 g₁ r₁ g r ∘ .inl)) n.1 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [w573246]
  have w780697 : w916375 y (Fin.appendEquiv g₁ g n) ∘ w573246 g₁ r₁ g r ∘ .inr =
      w916375 (y ∘ Sum.map (w573246 g₁ r₁ g r ∘ .inr) (w573246 g₁ r₁ g r ∘ .inr)) n.2 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [w573246]
  have m : ∀ u : Fin ((g₁ + g) + (r₁ + r)) → ℂ, (w228578 s T *ᵥ u) ∘ w573246 g₁ r₁ g r =
      Sum.elim (s *ᵥ (u ∘ w573246 g₁ r₁ g r ∘ .inl)) (T *ᵥ (u ∘ w573246 g₁ r₁ g r ∘ .inr)) := fun u => by
    rw [w228578, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  rw [w633501, w633501, w633501, ← w958366, d, d (w916375 _ _), d (w827376 _), ← Function.comp_assoc (w228578 s T *ᵥ _),
    ← Function.comp_assoc (w228578 s T *ᵥ _), m, Sum.elim_comp_inl, Sum.elim_comp_inr, ← u1, ← w780697]
  congr 1
  simp only [ofReal_add, ofReal_div, ofReal_ofNat]
  have k : ∀ a b c d e f : ℂ, (a + b) / 2 + (c + d + (e + f) / 2) = a / 2 + (c + e / 2) + (b / 2 + (d + f / 2)) :=
    fun a b c d e f => by ring
  exact k _ _ _ _ _ _

theorem v803332 : Function.Injective (v821038 : w570889 r → Fin r → ℚ) := by
  have k : ∀ p q : {p : Fin r × Fin r // p.1 ≤ p.2}, v821038 (some p) = v821038 (some q) → ∀ j,
      j = p.1.1 ∨ j = p.1.2 → j = q.1.1 ∨ j = q.1.2 := fun p q h j hj => by
    by_contra hc
    simpa only [v821038, Option.elim, if_pos hj, if_neg hc, one_ne_zero] using congrFun h j
  rintro (_ | p) (_ | q) h
  · rfl
  · simpa [v821038] using congrFun h q.1.1
  · simpa [v821038] using congrFun h p.1.1
  · have h1 := k p q h _ (.inl rfl)
    have h2 := k p q h _ (.inr rfl)
    have h3 := k q p h.symm _ (.inl rfl)
    have h4 := k q p h.symm _ (.inr rfl)
    have h5 := p.2
    have w911673 := q.2
    simp only [Fin.ext_iff, Fin.le_def] at h1 h2 h3 h4 h5 w911673
    exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem w124897 {R : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) (o : w570889 R) : ∃ o' : w570889 r, v821038 o' = v821038 o ∘ f := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl⟩
  have hi := fun j k => hf.injective.eq_iff (a := j) (b := k)
  by_cases ha : ∃ i, f i = a <;> by_cases hb : ∃ i, f i = b
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(a, b), hf.le_iff_le.1 h⟩, funext fun j => by simp [v821038, hi]⟩
  · obtain ⟨a, rfl⟩ := ha
    exact ⟨some ⟨(a, a), le_rfl⟩, funext fun j => by simp [v821038, hi, not_exists.1 hb j]⟩
  · obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(b, b), le_rfl⟩, funext fun j => by simp [v821038, hi, not_exists.1 ha j]⟩
  · exact ⟨none, funext fun j => by simp [v821038, not_exists.1 ha j, not_exists.1 hb j]⟩

theorem w782537 {R r' : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) {f' : Fin r' → Fin R} (hd : ∀ j i, f' j ≠ f i)
    (o' : w570889 r) : ∃ o : w570889 R, v821038 o ∘ f = v821038 o' ∧ v821038 o ∘ f' = v821038 none := by
  rcases o' with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some ⟨(f a, f b), hf.monotone h⟩, funext fun j => by simp [v821038, hf.injective.eq_iff],
      funext fun j => by simp [v821038, hd]⟩

end Prod

theorem w574240 (h2 : v972529) (hA : w468798.w073886) (h1 : w819929) (h3 : w907858) : w971503 := by
  have hc : ∀ {κ : Type} (m : κ → ℚ), v054026 (w827376 m) = fun j => (m j : ℂ) := fun m => funext fun j => by simp [v054026, w827376]
  refine fun g r => ⟨fun T hT => ⟨fun x b m => ?_, fun y b c hc => w058779 h2 h3 hT y b c hc fun p q =>
    ((h1 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1, w186915 hA hT, fun M k => ⟨?_, w521492 hT.1 _⟩⟩, fun g₁ r₁ M => ?_⟩
  · have e : ∀ k, (Sum.elim x (Sum.elim b (-m)) ∘ (w694113 g r).symm) (w694113 g r k) = Sum.elim x (Sum.elim b (-m)) k :=
      fun k => by simp
    generalize Sum.elim x (Sum.elim b (-m)) ∘ (w694113 g r).symm = Y at e ⊢
    rw [w924391 hT, show w351761 Y = x from funext fun i => e (.inl i), show w128421 Y = b from funext fun j => e (.inr (.inl j)),
      show v817012 Y = m from funext fun j => neg_eq_iff_eq_neg.2 (e (.inr (.inr j))), hc, hc]
    rfl
  · rw [w210605 hT, hc]; rfl
  · have s1 : StrictMono (Fin.castAdd r : Fin r₁ → _) := Fin.strictMono_castAdd r
    have s2 : StrictMono (Fin.natAdd r₁ : Fin r → _) := Fin.strictMono_natAdd r₁
    have hd : ∀ (j : Fin r) (i : Fin r₁), Fin.natAdd r₁ j ≠ Fin.castAdd r i := fun j i h => by
      have := congrArg Fin.val h
      have := i.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    choose ρ₁ w784983 using w124897 s1
    choose ρ₂ w885717 using w124897 s2
    refine ⟨fun k => (ρ₁ k.1, k.2 ∘ Sum.map (Fin.castAdd g) (Fin.castAdd g)),
      fun k => (ρ₂ k.1, k.2 ∘ Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)), fun s hs T hT k => ?_, fun k₁ k₂ h => ?_⟩
    · rw [w526797, w526797, w526797, w636874 hs hT]
      congr 2 <;> funext j <;> rcases j with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [w641847, w573246, w784983, w885717]
    · obtain ⟨o, w802905, w538570⟩ : ∃ o : w570889 (r₁ + r), v821038 o ∘ Fin.castAdd r = v821038 k₁.1 ∧ v821038 o ∘ Fin.natAdd r₁ = v821038 k₂.1 := by
        rcases h with h | h <;> rw [h]
        exacts [(w782537 s2 (fun j i => (hd i j).symm) _).imp fun _ => And.symm, w782537 s1 hd _]
      refine ⟨(o, Sum.elim (Fin.append (k₁.2 ∘ .inl) (k₂.2 ∘ .inl)) (Fin.append (k₁.2 ∘ .inr) (k₂.2 ∘ .inr))),
        Prod.ext (v803332 ((w784983 o).trans w802905)) (funext ?_), Prod.ext (v803332 ((w885717 o).trans w538570)) (funext ?_)⟩ <;>
        rintro (i | i) <;> simp

end w228282.B
