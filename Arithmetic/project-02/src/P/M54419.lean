module
public import P.M87490
public import P.M23312
public import P.M89604

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828 w232270 w997786
open Fintype (card)

theorem w615564 : w232270 := by
  intro hPL w482950 w842139 w932139 w091380 hFH w820497 w333706 w257914 w974015 w736958 w842046 hDF w914688 hCB w868705 w762939 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka w974735 hA w390116 w813786 hG w180066 hΛ w742125
  obtain ⟨w397415, w623903, w250855, hInv⟩ := w813786
  obtain ⟨θ, w965683, hθ⟩ := w742125
  have hX : 2 ≤ X := w390116.2.2.2.1
  have w861954 : 𝒢.s ≤ a' := w390116.1
  have w437825 : a' ≤ L := w390116.2.1
  have w262360 : 0 < L := w390116.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) w965683
    · exact h
  have w616628 : 𝒢.s ≤ card ι := by simpa using w623903.fintype_card_le_finrank
  have w419773 : card ι ≤ a := w397415.1.1
  have hrs : r + card β = 𝒢.s := by simpa using w250855.2
  have hra : r ≤ a := by omega
  have w821551 := (w639617 hra hka).trans w974735
  obtain ⟨h4, w536068, w619423⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at w821551 ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at w821551 ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (w859535 a' 10).trans hA
  have w732227 : w353121 a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have w450995 : ∀ N, N ≤ w353121 a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans w732227).trans (Nat.le_mul_of_pos_right _ w262360)
  have w752059 : ∀ N, N ≤ w353121 a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans w732227)
  have w574867 : 1 + w353121 a' 9 ≤ w353121 a' 10 := by simpa [w231645] using w418161 a' 0 9
  have w916902 : ∀ N, N ≤ w353121 a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N w262360) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (w574867.trans w732227))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ w353121 a' 10 := fun N hN =>
    have h1 : a' ≤ w353121 a' 1 := w974999 le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ w353121 a' 1 * w353121 a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = w353121 a' 2 := (w609903 a' 1 1).symm
      _ ≤ w353121 a' 10 := w220571 a' (by norm_num)
  have w513829 : ∀ N, N ≤ w353121 a' 10 → (N : ℝ) ≤ J := fun N hN => w113787 w390116 (w450995 N hN)
  have w535351 := ((w333706 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ w390116).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (w397415.1.2 l).2
  have hfR : ∀ l, 𝒢.w799124 X L (f l) := fun l => (w397415.1.2 l).1
  have w871397 : 𝒢.w131981 a' X L 4 := (w535351 a' L 0 w861954 w437825 w262360).2.1 4 (w916902 _ (w220571 a' (by norm_num)))
  have w413178 : ∀ (w862875 : Germ ℚ) (d : Derivation ℚ w862875.K w862875.K), d ∈ Submodule.span w862875.K (Set.range w862875.D) :=
    fun w862875 d => by
      rw [(w333706 ℚ w862875 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have w246587 : LinearIndependent ℚ (𝒢.w581994 (Sum.elim v u) f).row :=
    w570478 w333706 w257914 w871397 (by simpa using w861954) w250855.1 (w836189 w333706 𝒢 hX) hfR
      (fun _ => w413178 𝒢 _) w623903
  have w583444 : LinearIndependent ℚ (𝒢.w581994 v f).row := by
    rw [w846421] at w246587
    exact w246587.comp Sum.inl Sum.inl_injective
  have hng : ¬ w950587 (𝒢.z.val ∘ f) (w217348 ι) (𝒢.w581994 v f) (2 * J) :=
    w751421 w842046 w091380 w932139 w333706 w257914 ha0
      ((w535351 a L _ (w616628.trans w419773) (by omega) w262360).1
        (w752059 _ ((w915304 9 (by omega)).trans (w220571 a' (by norm_num)))))
      ⟨w397415, w623903, w250855, hInv⟩ hG w180066
  have w774704 := w091278 hFH _ _ θ hx w397415.2 (w513829 _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := w752503 hPL w482950 w842139 _ _ θ _ hx w583444 hθ none
  set M₀ := w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I₀ with w140021
  set γ₀ := M₀⁻¹ *ᵥ θ with w730233
  have w307351 : M₀ *ᵥ γ₀ = θ := by
    rw [w730233, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => w965683 (by rw [← w307351, h, mulVec_zero]))
  
  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have w362824 : 0 < w353121 a' 6 * L := Nat.mul_pos (w216371 a' 6) w262360
  obtain ⟨𝒢', ε, c, X', L', w827978, w734074, -, hs', hc, hT, w912989⟩ :=
    w736958 𝒢 a' X (w353121 a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := w220571 a' (show 3 ≤ 10 by norm_num); omega)
      ((w535351 a' _ _ w861954 (w437825.trans (Nat.le_mul_of_pos_left L (w216371 a' 6))) w362824).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (w589252 hr h4 hA)))
  have hX' : 2 ≤ X' := w912989.2.2.2.1
  have w566752 : 𝒢'.s ≤ a' := w912989.1
  have w878169 : L ≤ L' := (Nat.le_mul_of_pos_left L (w216371 a' 6)).trans w734074
  have w087178 : w353121 a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ w262360).trans w734074
  have w861133 : a' ≤ L' := w437825.trans w878169
  have w863646 : 0 < L' := w262360.trans_le w878169
  have w066127 := ((w333706 ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ w912989).2
  have w389283 : L' + w353121 a' 6 ≤ 2 * A * L' :=
    calc L' + w353121 a' 6 ≤ L' + L' := Nat.add_le_add_left w087178 _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have w573471 : ∀ L₁ k₁, L₁ + w353121 a' k₁ ≤ L' + w353121 a' 6 → L' ≤ L₁ → 𝒢'.w131981 a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (w066127 a' L₁ 0 w566752 (w861133.trans h') (w863646.trans_le h')).2.1 k₁ (h.trans w389283)
  have hc3 : ∀ j, j ≤ 5 → L' + w353121 a' j + w353121 a' 1 ≤ L' + w353121 a' 6 := fun j hj => by
    have h1 := w418161 a' j 1
    have h2 : w353121 a' (max j 1 + 1) ≤ w353121 a' 6 := w220571 a' (by omega)
    omega
  have w427754 : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + w353121 a' j + w353121 a' j' ≤ L' + w353121 a' 5 := fun j j' hj hj' => by
    have h1 := w418161 a' j j'
    have h2 : w353121 a' (max j j' + 1) ≤ w353121 a' 5 := w220571 a' (by omega)
    omega
  have w991231 : ∀ j, j ≤ 5 → L' + w353121 a' 5 + w353121 a' j ≤ L' + w353121 a' 6 := fun j hj => by
    have h1 := w418161 a' 5 j
    have h2 : w353121 a' (max 5 j + 1) ≤ w353121 a' 6 := w220571 a' (by omega)
    omega
  have w135205 : ∀ w862875 : Germ ℚ, w862875.z.val 0 = 0 := fun w862875 => by
    simp only [w439130.V.v294081.val, w862875.z.A.zero_mem, ↓reduceDIte]
    exact map_zero w862875.z.φ
  have w573277 : ∀ w862875 : Germ ℚ, w862875.z.val 1 = 1 := fun w862875 => by
    simp only [w439130.V.v294081.val, w862875.z.A.one_mem, ↓reduceDIte]
    exact map_one w862875.z.φ
  obtain ⟨n₁, v', u', hB', hlift, w279588⟩ :=
    w914688 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨w698232 (by omega) w827978 w878169 w250855.1, w250855.2⟩
  have w138183 : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have w557786 : 𝒢.w131981 a' X L 2 := (w535351 a' L 0 w861954 w437825 w262360).2.1 2 (w916902 _ (w220571 a' (by norm_num)))
  have w498977 : 𝒢.v810589 X L v := w736362 w250855.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.v502187 a' X L f := v339674 (by omega) (by omega) le_rfl le_rfl w397415.1
  have w422772 : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((w333706 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) w557786 (hfR l) (fun m => w498977.2 i m)).1
  have w687661 : ∀ l, 𝒢'.w799124 X' L' (ε.j (f l)) := fun l =>
    w974015.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (w781718 (by omega) w827978 w878169 (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (w631600 ε (hfR l).1).2
  have w821023 : 𝒢'.v502187 a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨w687661 l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (w821023.2 l).2 (by simp [h0, w135205])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have w163659 : ∀ i, 𝒢'.w799124 X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using w487452 (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have w374866 : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, w573277]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have w080318 : 𝒢'.v810589 X' L' v' := w736362 hB'.1 Sum.inl Sum.inl_injective
  
  obtain ⟨w744003, w246440, b, hbF, w847326, w285490⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (w573471 L' 4 (by have := w220571 a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => w821023.2 (I₀ i)⟩ w163659 w080318 (w279588 hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => w657843 ε f I₀ v v' w333706 w557786 w498977 hfU w138183 hI₀ y)
    (fun d hd h => w518554 ε f I₀ v v' w333706 w557786 w498977 hfU w138183 hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with w726349
  have w221876 : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have w956776 : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have w821262 : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans w619423
  have w259150 : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (w956776.trans w821262)
  have w444890 : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans w619423).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => w563317 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => w468145 ε f I₀ v v' w333706 w557786 w498977 hfU w138183 g₀ (fun i => (w163659 i).1) i
  have w247319 : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, w374866, mulVec_smul, ← w140021, w307351]
  have w964064 : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have w833412 : 𝒢'.w581994 (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.w581994 v f := by
    ext i l
    simp only [Germ.w581994, Matrix.of_apply, Function.comp_apply, w138183]
    exact (w631600 ε (w422772 i l)).2
  obtain ⟨n, f', w710892, w907755, hγ⟩ := w762939 𝒢' a' X' (L' + w353121 a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (w573471 _ 4 (by have := w427754 3 4 (by norm_num) (by norm_num); have := w220571 a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    w259150 (v339674 (by omega) le_rfl le_rfl (by omega) w821023)
    (w698232 (by omega) le_rfl (by omega) (w736362 w080318 Sum.inl Sum.inl_injective))
    (fun i => w653183 w333706 _ _ _ (w573471 L' 2 (by have := w220571 a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      w444890 (fun i => w687661 _) w163659 (fun m => w080318.2 _ m))
    (fun I hI => by
      rw [w964064, w833412] at hI ⊢
      rw [w247319, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact w774704 I hI)
  
  have w327293 : L' + w353121 a' 3 + w353121 a' 4 ≤ L' + w353121 a' 5 := w427754 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + w353121 a' j + w353121 a' j' ≤ L' + w353121 a' 6 := fun j j' hj hj' => by
    have := w427754 j j' hj hj'
    have := w220571 a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + w353121 a' 5 with hL₂
  have w003437 : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.w799124 X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, w563317 (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ w700153 R F γ := fun I hI => by
    obtain ⟨γ, w784540, w630788, w187471, hγt⟩ := hγ I (by rwa [w964064, w833412])
    refine ⟨γ, fun i => w781718 (by omega) le_rfl w327293 (w784540 i), ?_, w187471, ?_⟩
    · rw [w630788, w964064, w833412, w247319, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, w187471, hγt⟩ := hγ' I₀ hI₀
    have w167722 : γ = g₀ := w517746 ε f I₀ v v' w333706 w557786 w498977 hfU w138183 hI₀ γ g₀ w187471
    rw [w167722] at hγt
    intro i
    simpa [hg₀, i.2] using w265999 w221876 F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, w898539⟩ := w820497 ι (𝒢.z.val ∘ f) R
  have w526114 : 𝒢'.w131981 a' X' L₂ 4 := w573471 L₂ 4 (w991231 4 (by norm_num)) w003437
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := w710892.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ w419773) _))
  have w736285 : ∀ l, 𝒢'.w799124 X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨w781718 (by omega) le_rfl w003437 (w687661 l), (w821023.2 l).2⟩
    · exact ⟨w781718 (by omega) le_rfl w327293 (w710892.2 l).1, (w710892.2 l).2⟩
  have w963781 : 𝒢'.v502187 a' X' L₂ F := ⟨by simp; omega, w736285⟩
  have w960659 : 𝒢'.v810589 X' L₂ b :=
    w698232 (by omega) le_rfl (by have := w220571 a' (show 4 ≤ 5 by norm_num); omega) hbF
  have w244585 : 𝒢'.v810589 X' (L' + w353121 a' 4) v' := w698232 (by omega) le_rfl (Nat.le_add_right _ _) w080318
  have w747427 : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← w847326]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, w751008, w285842⟩ := w345065 w257914 (w573471 _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    w244585 hbF.2 w747427
  have w103922 : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact w566752
  have w295471 : 𝒢'.v810589 X' L₂ (Sum.elim v' u') := w698232 (by omega) le_rfl w003437 hB'.1
  have w312476 : LinearIndependent ℚ (𝒢'.w581994 (Sum.elim v' u') F).row :=
    w964455 w333706 w257914 ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF w557786 w526114
      (by omega) hfR w250855 ⟨w295471, hB'.2⟩ (fun i => w781718 (by omega) le_rfl w003437 (hc i).1) w246587
  have w487726 := w652048 w333706 (⟨w295471, hB'.2⟩ : 𝒢'.v185676 X' L₂ v' u')
  have w788789 : LinearIndependent ℚ (𝒢'.w581994 b F).row :=
    w570478 w333706 w257914 w526114 w103922 w960659 w295471 (fun l => (w736285 l).1) (fun i => w487726 _) w312476
  
  have w825079 : 𝒢'.w131981 a' X' L₂ 2 := w573471 L₂ 2 (w991231 2 (by norm_num)) w003437
  have w703266 : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((w333706 ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) w825079 (w736285 l).1 (fun i => w295471.2 (.inl m) i)).1
  have w013595 : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (w631600 ε (w422772 i l)).2
  have huF : 𝒢.v810589 X L u := w736362 w250855.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (w631600 ε ((w333706 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) w557786 (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with w799076
  have hP : (𝒢'.w581994 v' F).submatrix id Sum.inl = P * 𝒢.w581994 v f := by
    ext (m | m) l
    · simp [w799076, Matrix.mul_apply, Germ.w581994, hF, w138183, w013595]
    · simp [w799076, Matrix.mul_apply, Germ.w581994, hF, hnew, w135205]
  have w577635 : (𝒢'.w581994 u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.w581994 v f + (1 : Matrix β β ℚ) * (𝒢.w581994 u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.w581994, hF, (hlift _).2.2, hul]
  have hω : ∀ m, w563317 (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (w563317 (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (w563317 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun w247319 m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [w799076, mulVec, dotProduct]
    · have h0 : w563317 (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [w563317, hnew]
      rw [h0, w135205]
      exact ⟨𝒢'.z.A.zero_mem, by simp [w799076, mulVec, dotProduct]⟩
  have w506803 := w043853 F Sum.inl (𝒢.z.val ∘ f) (𝒢.w581994 v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP w703266 (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (w751008 y m).1) w285842
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, w563317 (F ∘ I) γ (b y) = w563317 (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ w700153 R F γ ∧
      ∀ i, 𝒢'.w799124 X' L₂ (γ i) ∧ (w440787 w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, w852892⟩ := w752503 hPL w482950 w842139 _ _ θ _ hx w583444 hθ w
    obtain ⟨γ, w784540, w630788, w187471, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => w800737 _ _ _ _ v' (fun m => ?_) (w747427 y), hγt,
      fun i => ⟨w784540 i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact w187471 m
      · simp [w563317, hnew, hF]
    · have w183926 : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((w544777 (𝒢.z.val ∘ f) (𝒢.w581994 v f) I)⁻¹ *ᵥ θ) i :=
        congrFun w630788 i
      rw [w183926, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact w852892 i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have w636282 := w868705 𝒢' a' X' L₂ R w744003 w246440 (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S w526114 w963781
    ⟨by simp; omega, fun i => ⟨w781718 (by omega) le_rfl w003437 (w687661 _), (w821023.2 _).2⟩⟩
    (fun i => w781718 (by omega) le_rfl w003437 (w163659 i)) w960659 w788789 w285490 hi₀ w221876 w506803 hper
  
  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have w417284 : w950587 (𝒢'.z.val ∘ F) (𝒢'.w581994 v' F) (𝒢'.w581994 u' F) G :=
    w932139.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.w581994 v f) (𝒢.w581994 u f)
      (𝒢'.w581994 v' F) (𝒢'.w581994 u' F) P 0 1 (Equiv.refl β) G G le_rfl hP w577635 (by simp) (by rw [hxF]; exact w180066)
  have w504320 := w651679 𝒢' b v' N F w285842 (fun y m => (w751008 y m).1) w703266
  have w688451 : w950587 (𝒢'.z.val ∘ F) (𝒢'.w581994 b F) (𝒢'.w581994 u' F) G :=
    w932139.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.w581994 v' F) (𝒢'.w581994 u' F) (𝒢'.w581994 b F) (𝒢'.w581994 u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using w504320) (by simp) (by simp) w417284
  have hσ : Matrix.fromRows (𝒢'.w581994 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.w581994 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.w581994 b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have w626430 := w932139.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.w581994 b F) (𝒢'.w581994 u' F)
    (Matrix.fromRows (𝒢'.w581994 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.w581994 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.w581994 u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact w054133 _ _) (by simp) (by simp) w688451
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    w287178 hbF.1 w847326 hB'.1.1
  set Φ : (Fin w744003 ⊕ (Fin w246440 ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin w744003) (Fin w246440) Unit).symm (Equiv.refl β) with he₁
  have w054826 : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have w866731 : 𝒢'.v810589 X' L₂ Φ := by
    refine ⟨w054826 ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [w960659.2 _ m, w960659.2 _ m, w960659.2 _ m, w295471.2 (.inr i) m]
  have w174878 : 𝒢'.w581994 Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.w581994 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.w581994 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.w581994 u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have w016481 : LinearIndependent ℚ (𝒢'.w581994 Φ F).row :=
    w570478 w333706 w257914 w526114 w103922 w866731 w295471 (fun l => (w736285 l).1) (fun i => w487726 _) w312476
  rw [w174878] at w016481
  have w394784 := w091380 (ι ⊕ Fin n) (Fin w744003) (Fin w246440 ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.w581994 u' F) G _
    (fun l => (w736285 l).2) w016481 w626430 w636282
  set w779527 := (Fintype.equivFin ((Fin w246440 ⊕ Unit) ⊕ β)).symm with w758808
  set u'' : Fin (card ((Fin w246440 ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (w779527 i) with hu''
  have w229182 : 𝒢'.w581994 u'' F = (Matrix.fromRows (𝒢'.w581994 (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.w581994 u' F)).submatrix w779527 id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.w581994, Matrix.of_apply]
    generalize w779527 i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin w744003) + card (Fin w246440 ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := w753938 hbF.1 w080318.1 w847326
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have w624311 : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin w744003) + card (Fin w246440 ⊕ Unit) + card β + 1) ^ 2) ≤ w353121 a' 10 := by
    have h1 : card (Fin w744003) + card (Fin w246440 ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin w744003) + card (Fin w246440 ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = w353121 a' 3 := by rw [w353121]; ring
      _ ≤ w353121 a' 10 := w220571 a' (by norm_num)
  have w112793 : w950587 (𝒢'.z.val ∘ F) (𝒢'.w581994 (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.w581994 u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine w764538 (w932139.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.w581994 (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.w581994 u'' F) 1 0 1 w779527 _ _ le_rfl (by simp) (by simp [w229182]) (by simp) w394784) ?_
    have hc : w246440 + 2 ≤ 2 * r := by simpa using w285490.rank.2
    have w000491 : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      w898539.trans (by simpa using mul_le_mul_of_nonneg_left w397415.2 (by norm_num : (0 : ℝ) ≤ 2))
    have w506181 := w513829 _ w624311
    have := w481552 (G := G) (Λ := Λ) hr hc ha0 hk w000491 (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin w744003) + card (Fin w246440 ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at w506181 ⊢; linarith)
    push_cast at this ⊢
    linarith
  
  have w231125 : 𝒢'.w262278 a' X' L₂ (A * L₂) J :=
    (w066127 a' L₂ (A * L₂) w566752 (w861133.trans w003437) (w863646.trans_le w003437)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((w220571 a' (by norm_num)).trans w087178) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ w353121 a' 1 := w974999 le_rfl
    have h2 : r * R ≤ w353121 a' 1 * w353121 a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact w513829 _ (h2.trans ((w609903 a' 1 1).symm.le.trans (w220571 a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := w619423
  have w632629 : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (w513829 0 (Nat.zero_le _))
  have w537161 : 𝒢'.v752461 a' X' L₂ J F := by
    refine ⟨w963781, ?_⟩
    rw [Fintype.sum_sum_type]
    refine w878772 w632629 ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using w397415.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using w907755 m
  have hDF : LinearIndependent ℚ (𝒢'.w581994 𝒢'.D F).row :=
    w570478 w333706 w257914 w526114 w103922 (w836189 w333706 𝒢' hX') w295471 (fun l => (w736285 l).1)
      (fun i => w487726 _) w312476
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin w744003)) w779527).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize w779527 z = w
      rcases w with w | w <;> rfl
  have w997305 : 𝒢'.w972198 a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨w537161, hDF, ⟨hΦ₂ ▸ w736362 w866731 e₂ e₂.injective, ?_⟩, w285490.w377306⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set w772004 := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), w744003, card ((Fin w246440 ⊕ Unit) ⊕ β), F ∘ w772004, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using w285490.rank.1, w231125, w531373 w772004 w997305, ?_⟩
  have h1 : 𝒢'.w581994 (b ∘ Sum.inl ∘ Sum.inl) (F ∘ w772004) = (𝒢'.w581994 (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id w772004 := rfl
  have h2 : 𝒢'.w581994 u'' (F ∘ w772004) = (𝒢'.w581994 u'' F).submatrix id w772004 := rfl
  unfold Germ.w979768
  rw [h1, h2]
  exact w376337 w932139 w772004 w112793

end w439130.V.w121505
