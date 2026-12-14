import P.M15545
import P.M16108
import P.M15827

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w810138.w557246 w228282.w642562
open w810138.w527224 (v574918 v657442 w977481 w385141)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma w004446 {ι ι' : Type} [Finite ι] [Finite ι'] (f : Matrix ι ι' ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : Matrix ι ι' ℤ, ∀ i j, (z i j : ℚ) = d * f i j := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : ι × ι' => f p.1 p.2
  choose z hz using hb
  exact ⟨b, nonZeroDivisors.coe_ne_zero b, fun i j => z (i, j), fun i j => by simpa using hz (i, j)⟩
lemma w465405 {G l : ℕ} (l1 : 1 < l) (U : Submodule ℚ (v460876 G ℚ)) (A : v460876 G ℤ)
    (h : ∀ n, ∃ B, v886128 B ∈ U ∧ w217070 (l ^ n) A B) : v886128 A ∈ U := by
  by_contra c
  obtain ⟨φ, h1, h2⟩ := U.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨d, d0, z, hz⟩ := w004446 fun i j => φ (single i j 1)
  have k : ∀ C : v460876 G ℤ, ((∑ i, ∑ j, C i j * z i j : ℤ) : ℚ) = d * φ (v886128 C) := fun C => by
    rw [matrix_eq_sum_single (v886128 C)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul, hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (v886128 C i j) = (C i j : ℚ) • single i j (1 : ℚ) by simp [v886128], map_smul, smul_eq_mul]; ring
  have w500368 := k A
  generalize ∑ i, ∑ j, A i j * z i j = t at w500368
  obtain ⟨B, hB, e⟩ := h t.natAbs
  obtain ⟨C, rfl⟩ := w343131.1 e
  have b : φ (v886128 B) = 0 := (Submodule.mem_bot ℚ).1 (h2 ▸ Submodule.mem_map_of_mem hB)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Int.cast_ne_zero.2 d0) h1 (w500368.symm.trans Int.cast_zero)
  rw [w415556, w475960, map_add, b, zero_add, map_smul, smul_eq_mul, mul_left_comm, ← k, ← Int.cast_mul,
    Int.cast_inj] at w500368
  have := Nat.le_of_dvd (Int.natAbs_pos.2 t0) (Int.natCast_dvd.1 ⟨_, w500368⟩ : l ^ t.natAbs ∣ t.natAbs)
  exact (Nat.lt_pow_self l1).not_ge this

def w219224 (g : ℕ) (S : w599178 r ℤ) : v460876 (g + r) ℤ := reindex (w694113 g r) (w694113 g r) (fromBlocks 0 0 0 (fromBlocks 0 S 0 0))
lemma w054135 (S : w599178 r ℤ) (x : v574918 (g + r)) : w219224 g S *ᵥ x = ∑ i, (S *ᵥ wt x) i • low ℤ g i := by
  have e : ∀ p, (w219224 g S *ᵥ x) (w694113 g r p) = ∑ q, fromBlocks 0 0 0 (fromBlocks 0 S 0 0) p q * x (w694113 g r q) := fun p => by
    change ∑ q, w219224 g S (w694113 g r p) q * x q = _
    rw [← (w694113 g r).sum_comp]; simp [w219224]
  refine w292313 ?_ ?_ ?_
  · simp only [map_sum, map_smul, w361567, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inl i)).trans (by simp [Fintype.sum_sum_type])
  · simp only [map_sum, map_smul, w057402]
    rw [← pi_eq_sum_univ']
    ext i; exact (e (.inr (.inl i))).trans (by simp [Fintype.sum_sum_type, mulVec, dotProduct, wt])
  · simp only [map_sum, map_smul, w765333, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inr (.inr i))).trans (by simp [Fintype.sum_sum_type])
lemma w865126 (S : w599178 r ℤ) (x y : v574918 (g + r)) : v657442 (w219224 g S *ᵥ x) y = -(wt y ⬝ᵥ S *ᵥ wt x) := by
  rw [w085235, w054135]
  simp only [map_sum, map_smul, w361567, w765333, w057402, smul_zero, Finset.sum_const_zero]
  rw [← pi_eq_sum_univ', w573509, zero_dotProduct, zero_add, zero_sub, dotProduct_comm]
lemma w263185 {S : w599178 r ℤ} {κ : w599178 r ℚ} {d : ℤ} (h : ∀ i j, (S i j : ℚ) = d * κ i j) :
    v886128 (w219224 g S) = (d : ℚ) • v602622 0 0 0 κ := by
  ext p q
  obtain ⟨p | p | p, rfl⟩ := (w694113 g r).surjective p <;> obtain ⟨q | q | q, rfl⟩ := (w694113 g r).surjective q <;>
    simp [v886128, w219224, v602622, w683382, h]
lemma w313531 {G : ℕ} (N : v460876 G ℤ) (x y : v574918 G) :
    v657442 (N *ᵥ x) y + v657442 x (N *ᵥ y) = x ⬝ᵥ (Nᵀ * J (Fin G) ℤ + J (Fin G) ℤ * N) *ᵥ y := by
  rw [v657442, v657442, ← vecMul_transpose N x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, add_mulVec, dotProduct_add]
lemma w128019 (p : w613553 (g + r)) : wt (Pi.single p 1) = 0 ∨ ∃ j, p = w694113 g r (.inr (.inr j)) ∧
    wt (Pi.single p 1) = Pi.single j 1 := by
  obtain ⟨p | p | p, rfl⟩ := (w694113 g r).surjective p
  · exact .inl (by ext j; simp [wt])
  · exact .inl (by ext j; simp [wt])
  · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
lemma v969489 {L : ℤ} (c2 : IsCoprime L 2) {N : v460876 (g + r) ℤ} (h1 : ∀ x y, L ∣ v657442 (N *ᵥ x) y - v657442 (N *ᵥ y) x)
    (h2 : ∀ x o, wt x = w569478 o → L ∣ v657442 (N *ᵥ x) x) (i p : w613553 (g + r)) : L ∣ N i p := by
  have one : ∀ p : w613553 (g + r), ∃ o, wt (Pi.single p 1 : v574918 (g + r)) = w569478 o := fun p => by
    rcases w128019 p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := w591638 j; exact ⟨o, h.trans e.symm⟩
  have k : ∀ q, L ∣ v657442 (N *ᵥ Pi.single p 1) (Pi.single q 1) := fun q => by
    obtain ⟨o, ho⟩ := one p
    obtain ⟨o', ho'⟩ := one q
    by_cases c : p = q
    · subst c; exact h2 _ o ho
    obtain ⟨w696705, h⟩ : ∃ o, wt (Pi.single p 1 + Pi.single q 1 : v574918 (g + r)) = w569478 o := by
      rw [map_add]
      rcases w128019 p with a | ⟨j, a, a'⟩
      · exact ⟨o', by rw [a, zero_add, ho']⟩
      rcases w128019 q with b | ⟨j', b, b'⟩
      · exact ⟨o, by rw [b, add_zero, ho]⟩
      obtain ⟨o, e⟩ := w280999 (i := j) (i' := j') (by rintro rfl; exact c (a.trans b.symm))
      exact ⟨o, by rw [a', b', e]⟩
    have := dvd_add (dvd_sub (dvd_sub (h2 _ _ h) (h2 _ _ ho)) (h2 _ _ ho')) (h1 (Pi.single p 1) (Pi.single q 1))
    rw [mulVec_add, w549792, w142327, w142327] at this
    exact c2.dvd_of_dvd_mul_left (by convert this using 1; ring)
  have := w720466 (l := L) (d := N *ᵥ Pi.single p 1) (fun n => by
    rw [v657442]
    refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
    have := (k q).neg_right
    rwa [← w640286, v657442, single_one_dotProduct] at this) i
  simpa using this
lemma w654159 {T : w300491 (g + r)} (h : (w676138 T).det ≠ 0) (j : Fin r) : w779923 T *ᵥ low ℂ g j ≠ 0 := by
  have e : w676138 T *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = low ℂ g j := by ext a; simp [w676138]
  have e' : (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : v460876 (g + r) ℂ) *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 =
      -Complex.I • Pi.single (.inr (Fin.natAdd g j)) 1 := by
    ext (a | a) <;> simp [one_apply, Pi.single_apply]
    split_ifs <;> simp
  intro c
  rw [← e, mulVec_mulVec, w779923, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), ← mulVec_mulVec, e', mulVec_smul, e] at c
  simpa [low] using congrFun c (.inl (Fin.natAdd g j))

theorem w927159 (sys : w055004) (w839721 : w903031) (w258653 : w781981) (w743280 : w008834) : w861704 := by
  intro g M lw r T k _ y O π c κ a w715738 w910977 w902116 w641158 w837908 sym w382937 w573381
  obtain ⟨d, d0, S, hS⟩ := w004446 κ
  have w926911 : (d : ℚ) ≠ 0 := by exact_mod_cast d0
  rw [← inv_smul_smul₀ w926911 (v602622 0 0 0 κ), ← w263185 hS]
  refine (w228282.v804134 T).smul_mem _ ?_
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · rw [w263185 (κ := κ) (d := 0) fun i => hr.elim i, Int.cast_zero, zero_smul]; exact zero_mem _
  have hT := w715738.1
  have w895946 : (π : ℂ) ≠ 0 := by exact_mod_cast w837908
  have w605845 := (Valuation.ne_zero_iff O.valuation).2 w895946
  have n0 : w228282.co M T (none, c none) ≠ 0 := fun e => by
    have := (w573381 ⟨(j₀, j₀), le_rfl⟩).2
    rw [e, div_zero, map_zero] at this
    exact zpow_ne_zero _ w605845 this.symm
  have w687516 := zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 n0)
  obtain ⟨κ', w269957, hκ, v2, -, -⟩ := w499190 (L := 1) (O := O) lw.1 (by simpa using w910977)
  have w404413 : ∀ o c', O.valuation (w554841 (c none) T (o, c')) ≤ O.valuation (w554841 (c none) T (o, c o)) := fun o c' => by
    simp only [w554841, F.v343061, map_div₀]; exact (div_le_div_iff_of_pos_right w687516).2 (w382937 o c')
  have one : O.valuation (w554841 (c none) T (none, c none)) = 1 := by rw [w554841, F.v343061, div_self n0, map_one]
  have G := w045960 O.valuation sys hT n0 hκ w269957 (fun c' => (w404413 none c').trans one.le) fun b => by
    obtain ⟨c', h1, h2⟩ := w902116 b
    refine ⟨c', h1, le_antisymm ((w404413 none c').trans one.le) ?_⟩
    rw [w554841, F.v343061, map_div₀, one_le_div₀ w687516]; exact h2 _
  have hv' : ∀ o : w570889 r, ∃ j : ℤ, O.valuation (w554841 (c none) T (o, c o)) = O.valuation (π : ℂ) ^ j ∧
      w569478 o ⬝ᵥ S *ᵥ w569478 o = d * j := by
    rintro (_ | o)
    · exact ⟨0, by rw [one, zpow_zero], by rw [mul_zero]; exact zero_dotProduct _⟩
    · refine ⟨a o, (w573381 o).2, Int.cast_injective (α := ℚ) ?_⟩
      rw [Int.cast_mul, ← (w573381 o).1]
      simp only [w693447, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, hS, w742841, Finset.mul_sum, v821038,
        Option.elim_some]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w763186 : Sᵀ = S := by
    ext i j
    exact Int.cast_injective (α := ℚ) (by rw [transpose_apply, hS, hS, sym.apply])
  obtain ⟨p, p0, vp⟩ := w582881 O (w351632 k π.2) w895946 w641158
  obtain ⟨u, E⟩ := w429696 (O.comap (algebraMap k ℂ)) p0 (by rw [w559312]; simpa using vp)
  obtain ⟨ϖ, hϖ⟩ := u.valuation_exists_uniformizer k
  have lt : ∀ x : k, O.valuation (x : ℂ) < 1 ↔ u.valuation k x < 1 := fun x =>
    (w559312 O (algebraMap k ℂ) x).symm.trans E.lt_one_iff_lt_one
  obtain ⟨a₁, a0, ha⟩ : ∃ a₁ : ℕ, 0 < a₁ ∧ u.valuation k π = u.valuation k (ϖ ^ a₁) := by
    have z := (Valuation.ne_zero_iff (u.valuation k)).2 w837908
    have := (lt π).1 w641158
    rw [← WithZero.exp_log z, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    refine ⟨(-WithZero.log (u.valuation k π)).toNat, by omega, ?_⟩
    rw [map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg,
      WithZero.exp_log z]
  obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (a₁ + p + M + 2 * (g + r) + 1)
  have w161593 : O.valuation (l : ℂ) = 1 := le_antisymm (w628849 _ l) (not_lt.1 fun c => by
    have := Nat.le_of_dvd (by omega) (w790654 _ lp c vp); omega)
  have w831843 : ∀ A : v460876 (g + r) ℤ, v886128 A ∈ w902915 ⊥ T → v886128 (w219224 g S * A - A * w219224 g S) ∈ w902915 ⊥ T := fun A hA =>
    w465405 lp.one_lt (w902915 ⊥ T).toSubmodule _ fun n => by
      obtain ⟨N, s, cs, ⟨w110838, -⟩, w962180, hq⟩ := w839721 g r M lw (c none) T k y ⊥ l n a₁ O π ϖ w715738 n0
        (fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero) lp (by omega)
        (by rw [map_mul, w910977, w161593, one_mul]) ϖ.2
        (fun e => WithZero.exp_ne_zero (hϖ.symm.trans (by rw [show ϖ = 0 from Subtype.ext e, map_zero])))
        ((lt ϖ).2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
        (fun x hx h => (w042375 O (algebraMap k ℂ) ⟨x, hx⟩ ϖ).1 ((E _ _).2 (by
          simpa [hϖ] using w406362 ((lt ⟨x, hx⟩).1 h) 1)))
        (by simpa using (v930350 O (algebraMap k ℂ) _ _).1 (E.eq_iff.2 ha))
        (fun e => by have := Nat.le_of_dvd a0 e; omega)
      have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
      generalize l ^ n = L at cs w110838 w962180 hq lo ⊢
      have w763331 := lo.pos.ne'
      obtain ⟨w964446, w371231⟩ := w962776 sys w763331 hT n0
      obtain ⟨ψ, t⟩ := w964446.v401834 O.valuation w371231 (by omega) v2
      obtain ⟨C, hC⟩ := (w343131 (N := L) (A := Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) (B := 0)).1
        fun i j => by rw [sub_zero]; exact w110838 i j
      have z := v969489 (L := L) (N := d • N + s • w219224 g S)
        (by obtain ⟨k, hk⟩ := lo; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩) (fun x y => by
          have := w313531 N x y
          rw [hC, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul, w640286 (N *ᵥ y) x] at this
          have s2 : wt y ⬝ᵥ S *ᵥ wt x = wt x ⬝ᵥ S *ᵥ wt y := by
            rw [dotProduct_mulVec, ← mulVec_transpose, w763186, dotProduct_comm]
          simp only [add_mulVec, smul_mulVec, w549792, w404260, w865126]
          exact ⟨d * (x ⬝ᵥ C *ᵥ y), by linear_combination d * this - s * s2⟩) fun x o hx => by
          obtain ⟨j, w630743, w367541⟩ := hv' o
          obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • x)
          obtain ⟨b, t', w130284, e⟩ := hq x η (L ^ 2) j ⟨by positivity, by
            rw [hη, t.w987732 (by omega) (w015622 _ sys hT n0 v2 G w763331 t) (b := (4 : ℤ) • w784294 g (w569478 o))
              (by rw [map_smul, map_smul, w832776, hx]), w660948 _ sys hT n0 hκ w269957 v2 G w763331 t o _ (w404413 o), w630743]⟩
          obtain ⟨w, hw⟩ := w130284.symm.dvd_of_dvd_mul_left (z := s * j - v657442 (N *ᵥ x) x) ⟨b, mul_left_cancel₀
            (pow_ne_zero 2 (by omega : (L : ℤ) ≠ 0)) (by push_cast at e; linear_combination e)⟩
          simp only [add_mulVec, smul_mulVec, w549792, w404260, w865126, hx]
          exact ⟨-(d * w), by linear_combination (-d) * hw - s * w367541⟩
      obtain ⟨Z, w512847⟩ := (w343131 (N := L) (A := d • N + s • w219224 g S) (B := 0)).1 fun i j => by rw [sub_zero]; exact z i j
      obtain ⟨B, hB, e⟩ := w962180 A hA
      obtain ⟨Y, hY⟩ := w343131.1 e
      obtain ⟨α, β, w085426⟩ := cs
      refine ⟨(-(α * d)) • B, w475960 _ B ▸ (w902915 ⊥ T).smul_mem _ hB,
        w343131.2 ⟨α • (Z * A - A * Z - d • Y) + β • (w219224 g S * A - A * w219224 g S), ?_⟩⟩
      have h1 := congrArg (· * A) w512847
      have h2 := congrArg (A * ·) w512847
      simp only [add_mul, mul_add, zero_add, smul_mul_assoc, mul_smul_comm] at h1 h2
      have h3 := congrArg (· • (w219224 g S * A - A * w219224 g S)) w085426
      linear_combination (norm := module) α • h1 - α • h2 - (α * d) • hY - h3
  have adm := ((w743280 g r).2.2 T hT).1
  obtain ⟨A', hA', ne⟩ : ∃ A ∈ w228282.v804134 T, A *ᵥ low ℚ g j₀ ≠ 0 := by
    by_contra! c
    refine w654159 (w258653 g r T hT).1 j₀ (Submodule.span_induction (p := fun X _ => X *ᵥ low ℂ g j₀ = 0) ?_ (zero_mulVec _)
      (fun X Y _ _ a b => by rw [add_mulVec, a, b, add_zero]) (fun t X _ a => by rw [smul_mulVec, a, smul_zero]) adm.2.2)
    rintro _ ⟨A, hA, rfl⟩
    ext i
    have := congrFun (c A hA) i
    simpa [low, w228282.toC] using this
  obtain ⟨e, e0, A, hA⟩ := w004446 A'
  have eA : v886128 A = (e : ℚ) • A' := by ext i j; exact hA i j
  have w636913 : v886128 A ∈ w228282.v804134 T := eA ▸ (w228282.v804134 T).smul_mem _ hA'
  obtain ⟨w067502, t, ht⟩ := adm.2.1 _ w636913
  have t0 : t ≠ 0 := fun c => ne (by
    have := ht j₀
    rw [c, zero_smul, eA, smul_mulVec, smul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast e0))
  obtain ⟨t, rfl⟩ : ∃ t' : ℤ, (t' : ℚ) = t :=
    ⟨A (.inl (Fin.natAdd g j₀)) (.inl (Fin.natAdd g j₀)), by simpa [low, v886128] using congrFun (ht j₀) (.inl (Fin.natAdd g j₀))⟩
  have a1 : ∀ j, A *ᵥ low ℤ g j = t • low ℤ g j := fun j => funext fun i => Int.cast_injective (α := ℚ) (by
    simpa [low, v886128, Pi.single_apply] using congrFun (ht j) i)
  have w150603 : ∀ X : v460876 (g + r) ℤ, v886128 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have a2 : Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A = 0 :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change v886128 _ = v886128 _
      have w403562 : v886128 (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by
        ext (i | i) (j | j) <;> simp [v886128, J, one_apply]
      rw [w150603, w150603, map_add, map_mul, map_mul, map_zero, ← w150603 (J _ _), w403562]; exact w067502)
  have a3 : ∀ x, wt (A *ᵥ x) = (-t) • wt x := fun x => funext fun j => by
    have := w313531 A x (low ℤ g j)
    rw [a2, zero_mulVec, dotProduct_zero, a1, w732171] at this
    simp only [w085235, w361567, w765333, w057402, w114438, dotProduct_zero, dotProduct_single_one] at this
    rw [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have w059037 : w219224 g S * A - A * w219224 g S = (-(2 * t)) • w219224 g S := ext_iff_mulVec.2 fun x => by
    have w747348 : A *ᵥ (w219224 g S *ᵥ x) = t • w219224 g S *ᵥ x := by
      simp only [w054135, mulVec_sum, mulVec_smul, a1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    have w583709 : w219224 g S *ᵥ (A *ᵥ x) = (-t) • w219224 g S *ᵥ x := by
      simp only [w054135, a3, mulVec_smul, Finset.smul_sum, Pi.smul_apply, smul_assoc]
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w747348, w583709, smul_mulVec]; module
  have back : ∀ 𝔥 : Lie (g + r), v886128 (w219224 g S * A - A * w219224 g S) ∈ 𝔥 → v886128 (w219224 g S) ∈ 𝔥 := fun 𝔥 h => by
    have := 𝔥.smul_mem ((-(2 * t) : ℤ) : ℚ)⁻¹ h
    rwa [w059037, w475960, inv_smul_smul₀ (by push_cast; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero t0))] at this
  have mu : w240665 ⊥ T = w228282.v804134 T := sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp))
  have w456038 := ((LieSubalgebra.mem_inf _ _ _).1 (back _ (w831843 A ((LieSubalgebra.mem_inf _ _ _).2
    ⟨(w240665 ⊥ T).le_normalizer (mu.ge w636913), LieSubalgebra.subset_lieSpan (adm.2.1 _ w636913)⟩)))).1
  rw [mu] at w456038
  refine back _ ?_
  rw [w150603, map_sub, map_mul, map_mul]
  exact (LieSubalgebra.mem_normalizer_iff _ _).1 w456038 _ w636913

end w228282.w557246
