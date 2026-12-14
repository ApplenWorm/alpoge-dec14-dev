import P.M17151

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One
open w439130.V.w214750.v126221 (subst)
open Fintype (card)
open w442852 (w276559 w349370 w326829 w231464
  w954167 w903527)
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

namespace w616800

theorem w002415 (hB : w450958) {τ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem w721313 (hB : w450958) {τ : Type} (i : τ) : v992012 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem w975226 (hB : w450958) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, v992012 g (M i j)) :
        v992012 (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem w684501 (N g W D l' : ℕ) :
    w023100 N g + g + 1 ≤ w085921 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        w085921 N g W D l' := by
  have h1 : w023100 N g + g + 1 ≤ w085921 N g W D l' := by
    unfold w085921
    have := Nat.le_mul_of_pos_left (w023100 N g + g + 2)
      (by positivity : 0 < 100 * (w988167 N W D l' + w023100 N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ w023100 N g := by
    unfold w023100
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem w968304 (hB : w450958) {τ : Type} {g : ℕ} (w : τ → F) {P : MvPolynomial τ ℤ}
    (hP : v992012 g P) : w913216 g w (aeval w P) :=
  ⟨P, 1, hP, w002415 hB g, by simp, by simp⟩

theorem w926688 (hB : w450958) {τ τ' : Type} {g : ℕ} (w : τ' → F) (f : τ → τ') {y : F}
    (hy : w913216 g (w ∘ f) y) : w913216 g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, w903527 hB ha f,
      w903527 hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem w770396 (hB : w450958) {τ : Type} {g : ℕ} {w : τ → F} {y : F}
    (hy : w913216 g w y) (i : τ)
    (hi : w i ≠ 0) : w913216 (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : v963597 σ r) {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)

theorem w217406 (hB : w450958) (hT : w319058) (hS : 𝓛.v074912 g)
    (w552858 : w588642 𝓛 c₀ x V A)
    (hν : ∀ b l, w913216 g (Sum.elim c' x) (ν b l)) (k : v115311 (σ ⊕ Fin r) s 𝓛.s r') :
    w913216 (w023100 (card σ + r) g + g + 1) (Sum.elim (Sum.elim c₀ c') x)
      (w238639 (w426520 ε x V A ν) k) := by
  have hc : Sum.elim c₀ x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine w326829 hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        w002415 hB 1, by simp, by simp [w238639, w426520]⟩
  · have h := (hT σ r g 𝓛 x V A hS w552858 l).1 (ε a)
    rw [hc] at h
    exact w326829 hB (by omega) (w770396 hB (w926688 hB _ _ h) (Sum.inr l)
        (w552858.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS w552858 l).2 a
    rw [hc] at h
    exact w326829 hB (by omega) (w770396 hB (w926688 hB _ _ h) (Sum.inr l)
        (w552858.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact w326829 hB (by omega) (w770396 hB (w926688 hB _ _ h) (Sum.inr l)
        (w552858.ne_zero l))

omit [DecidableEq σ] in
theorem w689006 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (v115311 (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [v115311, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem w559675 (hr' : r' ≤ card σ) :
    card (v696134 (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [v696134, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem w874534 (hB : w450958) (hT : w319058) (hQ : w344055)
    (hS : 𝓛.v074912 g)
    (w552858 : w588642 𝓛 c₀ x V A) (hν : ∀ b l, w913216 g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : F} (P Q : MvPolynomial (v115311 (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : v992012 b P)
    (hQb : v992012 b Q)
    (hb : b ≤ w988167 (card σ + r) W D l' + w023100 (card σ + r) g)
    (w883883 : y = aeval (w238639 (w426520 ε x V A ν)) P / aeval (w238639 (w426520 ε x V A ν)) Q)
    (hy : y ≠ 0) :
    w913216 (w085921 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  subst w883883
  have h := hQ hB b (w023100 (card σ + r) g + g + 1) _ (v115311 (σ ⊕ Fin r) s 𝓛.s r') F
    (Sum.elim (Sum.elim c₀ c') x) (w238639 (w426520 ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (w217406 𝓛 ε c' x V A ν hB hT hS w552858 hν) (w903527 hB hP _)
        (w903527 hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine w326829 hB ?_ h
  have hcard := w689006 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (v115311 (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold w085921
  generalize card σ + r = N at *
  generalize w988167 N W D l' = C at *
  generalize w023100 N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring

theorem w395117 (hB : w450958) (hT : w319058) (hQ : w344055)
    (hN : w613565)
    (hC : w555524) (hS : 𝓛.v074912 g) (w552858 : w588642 𝓛 c₀ x V A)
    (hν : ∀ b l, w913216 g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : w289150 σ s 𝓛.s r)
    (hκ : κ.v703907 (w426520 ε x V A ν) W) {y : F}
    (hy0 : y ≠ 0) (hy : y = κ.v929462 (w426520 ε x V A ν) ∨
        (∃ i, y = κ.v408170 (w426520 ε x V A ν) i) ∨
      y = (κ.w464261 (w426520 ε x V A ν) D W l').1 / (κ.w464261 (w426520 ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.v493246 (w426520 ε x V A ν) i).1 / (κ.v493246 (w426520 ε x V A ν) i).2.1) :
    w913216 (w085921 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  set z := w426520 ε x V A ν
  set gen := w107888 (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (w238639 z) : MvPolynomial _ ℤ →ₐ[ℤ] F).toRingHom = z := by
    simp only [gen, w636955.map, w107888, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ F (aeval (w238639 z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨w747348, w583709, w462446, w810668, w623347⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : F} P Q hP hQb => w874534 𝓛 ε c' x V A ν hB hT hQ hS w552858 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 w583709 (w002415 hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (w747348 i) (w002415 hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ w810668 w623347 (by rw [h4]; rfl) hy0
  · exact key _ _ (w462446 i).1 (w462446 i).2 (by rw [h3 i]; rfl) hy0

end w616800

open w616800 in
theorem w182030 : w616800 := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 F _ c₀
    ε c' x V A ν span hS w552858 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨w394289, w765810⟩ := w684501 (card σ + r) g W D l'
  set z := w426520 ε x V A ν with hz
  set w := Sum.elim (Sum.elim c₀ c') x with hw
  have hc : Sum.elim c₀ x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim c₀ (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : F} (w353565 : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), v992012 n w353565 →
      n ≤ w085921 (card σ + r) g W D l' → y = aeval w w353565 →
          w913216 (w085921 (card σ + r) g W D l') w y := by
    rintro n y w353565 hP hn rfl
    exact w326829 hB hn (w968304 hB w hP)
  classical
  obtain ⟨hfin, w725415⟩ := hL σ s 𝓛.s r W
  let T : w289150 σ s 𝓛.s r → Finset F := fun κ => insert (κ.v929462 z)
    (insert ((κ.w464261 z D W l').1 / (κ.w464261 z D W l').2.1)
      (Finset.univ.image (κ.v408170 z) ∪ Finset.univ.image fun i =>
          (κ.v493246 z i).1 / (κ.v493246 z i).2.1))
  let U : Finset F := (Finset.univ.image (w238639 z) ∪ {aeval x (v882934 fun i => subst c₀ (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else w021680 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑U := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
              (fun i => (κ.v493246 z i).1 / (κ.v493246 z i).2.1)
            (Finset.mem_univ i))))
  have w236722 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (v696134 (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : U.card ≤ card (v115311 (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (v696134 (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => w236722 κ))
  refine ⟨U.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ w410924 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact w725415
    have h1 := w689006 𝓛 hs hs' hr'
    have h2 := w559675 (r := r) hr'
    have h3 : card σ + r + 3 + card (v696134 (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold w888162
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize w410924 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have w911673 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact w326829 hB w394289 (w217406 𝓛 ε c' x V A ν hB hT hS w552858 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (w975226 hB _ fun i j => w903527 hB (w954167 hB (hS.2.2 i) _) _)
        (by simpa using w765810 r (by omega)) ?_
      rw [v882934, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          w349370, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (w975226 hB _ fun i j => ?_) (w765810 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact w002415 hB _
        · exact w231464 hB _
        · exact w903527 hB (w954167 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, w276559, ← hcR]
    · refine w874534 𝓛 ε c' x V A ν hB hT hQ hS w552858 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (v115311 (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (w975226 hB (g := 1) _ fun i j => ?_) (w002415 hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact w721313 hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold w023100
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [w238639]
    · exact w395117 𝓛 ε c' x V A ν hB hT hQ hN hC hS w552858 hν hr' D W l' κ hκ hy0 hy

end w439130.v274497.v827334
