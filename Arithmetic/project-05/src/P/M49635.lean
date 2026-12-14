module
public import P.M62659

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open NumberField MvPolynomial Module w439130.V w439130.V.w618655

section Values
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem w557432 {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := dif_pos h

theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]; exact map_zero z.φ

theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z (add_mem hx hy), w557432 z hx, w557432 z hy, ← map_add]; rfl

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy, ← map_mul]; rfl

theorem v009364 (k : ℕ) : z.val (k : K) = k := by
  have hk : (⟨(k : K), natCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [w557432 z (natCast_mem _ k), hk, map_natCast]

theorem v511997 : z.val 1 = 1 := by simpa using v009364 z 1

theorem v082918 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v767216 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      v854966 z (h i (Finset.mem_insert_self _ _)) (sum_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem w427006 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v511997 z
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      v939105 z (h i (Finset.mem_insert_self _ _)) (prod_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem v855644 {x : K} (hx : x ∈ z.A) (k : ℕ) : z.val (x ^ k) = z.val x ^ k := by
  simpa using w427006 z (Finset.univ : Finset (Fin k)) (fun _ => x) fun _ _ => hx

theorem w382322 [CharZero F] (k : ℕ) (hk : 0 < k) (h : (k : K)⁻¹ ∈ z.A) : z.val ((k : K)⁻¹) = (k : F)⁻¹ := by
  have hK : (k : K) ≠ 0 := by
    intro h0
    have := congrArg z.val h0
    rw [v009364, v767216] at this
    exact (Nat.cast_ne_zero.2 hk.ne') this
  have h1 := v939105 z (natCast_mem _ k) h
  rw [mul_inv_cancel₀ hK, v511997, v009364] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

end Values

theorem w253963 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ ι : Type} [Fintype Θ]
    [Nonempty Θ] (f : ι → F) (a : ι → Θ → F) (L : Θ → F) (B : ℝ) (hB : 0 ≤ B) (ha : ∀ s θ, w (a s θ) ≤ B)
    (hf : ∀ s, f s = ∑ θ, a s θ * L θ) : ∃ θ, ∀ s, w (f s) ≤ B * w (L θ) := by
  obtain ⟨w930615, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨w930615, fun s => ?_⟩
  rw [hf s]
  refine w306279.w266678 w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

variable (S : w192698) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

open Classical in
theorem w002175 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : w185648 S θ lam y j b l ε ∈ v157218 S θ lam y hθ n w107538 := by
  simp only [v157218, w223371, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem w386947 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p) (l : Fin (S.r + 1)) :
    w537644 S θ lam y hθ j b i l ∈ v157218 S θ lam y hθ n w107538 := by
  simp only [v157218, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem w133398 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (j : Fin N) : ((n j : gen (v220501 θ lam y)))⁻¹ ∈ v157218 S θ lam y hθ n w107538 := by
  simp only [v157218, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))))

open Classical in
theorem w300680 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (β : Fin d → gen (v220501 θ lam y)) (hβ : ∀ i, β i ∈ w223371 S θ lam y)
    (h0 : w593078 S θ lam y w107538 β ≠ 0) : β ∈ frames S θ lam y w107538 ∧
      w593078 S θ lam y w107538 β ∈ v157218 S θ lam y hθ n w107538 := by
  have hF : β ∈ frames S θ lam y w107538 := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hβ, h0⟩
  refine ⟨hF, ?_⟩
  simp only [v157218, Finset.mem_union]
  exact Or.inr (Finset.mem_image.2 ⟨β, hF, rfl⟩)

theorem w668384 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    {F : Type} [Field F] (z : v294081 (gen (v220501 θ lam y)) F) (hA : ∀ t ∈ v157218 S θ lam y hθ n w107538, t ∈ z.A)
    (hx : ∀ b, v812463 (v220501 θ lam y) b ∈ z.A) (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2)
    (hb : z.val (v779970 S θ lam y j b) ≠ 0) :
    z.val (w185648 S θ lam y j b l ε) =
      z.val (v779970 S θ lam y j l) / z.val (v779970 S θ lam y j b) + ((ε : ℕ) : F) := by
  have w569935 := hA _ (w002175 S θ lam y hθ n w107538 j b l ε)
  have w618899 := w193277 S θ lam y z hx j l
  have hpb := w193277 S θ lam y z hx j b
  have hyb : v779970 S θ lam y j b ≠ 0 := fun h0 => hb (by rw [h0, v767216])
  have hq : w185648 S θ lam y j b l ε - ((ε : ℕ) : gen (v220501 θ lam y)) ∈ z.A := sub_mem w569935 (natCast_mem _ _)
  have hK : (w185648 S θ lam y j b l ε - ((ε : ℕ) : gen (v220501 θ lam y))) * v779970 S θ lam y j b =
      v779970 S θ lam y j l := by
    simp [w185648, div_mul_cancel₀ _ hyb]
  have h1 := v939105 z hq hpb
  rw [hK] at h1
  have h2 : z.val (w185648 S θ lam y j b l ε) =
      z.val (w185648 S θ lam y j b l ε - ((ε : ℕ) : gen (v220501 θ lam y))) + ((ε : ℕ) : F) := by
    rw [← v009364 z (K := gen (v220501 θ lam y)) (ε : ℕ), ← v854966 z hq (natCast_mem _ _), sub_add_cancel]
  rw [h2, h1, mul_div_cancel_right₀ _ hb]

open Classical in
theorem w095826 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.w402805 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.v080867 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (J : Fin d → Fin p) {F : Type} [Field F] [CharZero F] (z : v294081 (gen (v220501 θ lam y)) F)
    (hA : ∀ t ∈ v157218 S θ lam y hθ n w107538, t ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (v779970 S θ lam y j b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2) (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0)
    (hε : ∀ l ∉ S.ω.Λ b, z.val (w185648 S θ lam y j b l (ε l)) ≠ 0) :
    z.val (v015178 S θ lam y hθ n o j₀ w107538 J) = ∑ τ : Fin d → Fin (S.r + 1),
      ((n j : F)⁻¹ ^ d * ∏ i, z.val (w537644 S θ lam y hθ j b (J i) (τ i)) *
        (if τ i ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (w593078 S θ lam y w107538 fun i => w185648 S θ lam y j b (τ i) (ε (τ i))) := by
  have hyb : y (j, b) ≠ 0 := fun h0 => hb (by
    rw [show v779970 S θ lam y j b = 0 from Subtype.ext h0, v767216])
  have w019283 : ∀ l ∉ S.ω.Λ b, w185648 S θ lam y j b l (ε l) ≠ 0 := fun l hl h0 => hε l hl (by rw [h0, v767216])
  rw [w032922 S θ lam y hθ n o w hy j₀ w107538 J j b hyb ε hε0 w019283]
  have hc : ∀ i l, w537644 S θ lam y hθ j b i l ∈ z.A := fun i l =>
    hA _ (w386947 S θ lam y hθ n w107538 j b i l)
  have hg : ∀ l, (if l ∈ S.ω.Λ b then 1 else w185648 S θ lam y j b l (ε l)) ∈ z.A := by
    intro l
    split_ifs
    · exact one_mem _
    · exact hA _ (w002175 S θ lam y hθ n w107538 j b l (ε l))
  have w247319 : ∀ l, z.val (if l ∈ S.ω.Λ b then 1 else w185648 S θ lam y j b l (ε l)) =
      if l ∈ S.ω.Λ b then 1 else z.val (w185648 S θ lam y j b l (ε l)) := by
    intro l
    split_ifs
    · exact v511997 z
    · rfl
  have hlj : ∀ τ : Fin d → Fin (S.r + 1),
      w593078 S θ lam y w107538 (fun i => w185648 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := by
    intro τ
    by_cases h0 : w593078 S θ lam y w107538 (fun i => w185648 S θ lam y j b (τ i) (ε (τ i))) = 0
    · rw [h0]; exact zero_mem _
    · exact hA _ (w300680 S θ lam y hθ n w107538 _
        (fun i => Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩) h0).2
  have hinv := hA _ (w133398 S θ lam y hθ n w107538 j)
  have hp : ∀ τ : Fin d → Fin (S.r + 1), ∏ i, w537644 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else w185648 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    prod_mem fun i _ => mul_mem (hc _ _) (hg _)
  have w220495 : ∀ τ : Fin d → Fin (S.r + 1), (∏ i, w537644 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else w185648 S θ lam y j b (τ i) (ε (τ i)))) *
      w593078 S θ lam y w107538 (fun i => w185648 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    mul_mem (hp τ) (hlj τ)
  rw [v939105 z (pow_mem hinv _) (sum_mem fun τ _ => w220495 τ), v855644 z hinv,
    w382322 z _ (hy j).1 hinv, v082918 z _ _ fun τ _ => w220495 τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [v939105 z (hp τ) (hlj τ), w427006 z _ _ fun i _ => mul_mem (hc _ _) (hg _)]
  rw [Finset.prod_congr rfl fun i _ => by rw [v939105 z (hc _ _) (hg _), w247319]]
  ring

end w387988.w430892.w870462
