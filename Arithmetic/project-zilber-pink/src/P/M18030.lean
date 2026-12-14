import P.M57742
import P.M64233

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField
variable {g r : ℕ}

lemma w175206 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w022064 y = w022064 x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [w022064, mul_div_mul_left _ _ s0]
lemma w958780 {κ : Type} {x y : κ → ℂ} (hx : x ≠ 0) (h : w022064 y = w022064 x) : w478944 x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj : x j ≠ 0 := hj
  have yj : y j ≠ 0 := fun c => by simpa [w022064, c, hj] using congrFun h (j, j)
  refine ⟨y j / x j, div_ne_zero yj hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  rw [div_eq_iff yj] at this
  rw [Pi.smul_apply, smul_eq_mul, this]; ring
lemma w606481 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.v089376 X θ σ p p') :
    w022064 (θ p') = fun i => σ (w022064 (θ p) i) := by
  rw [w175206 h.2.2]; ext i; simp [w022064]
lemma w481614 {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) {σ : ℂ ≃+* ℂ} {T T' : w300491 (g + r)}
    (h : F.v089376 (w982834 g r) (w228282.co M) σ T T') : F.v089376 (w982834 g r) D.θ σ T T' := by
  obtain ⟨h1, h2, s, s0, e⟩ := h
  obtain ⟨j, -⟩ := Function.ne_iff.1 (D.v164908 h1)
  refine ⟨h1, h2, s ^ (D.α j).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  rw [(D.hom j i).1]
  simp only [v974137.θ, v454453, e, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod, map_pow, Finsupp.degree_apply]
lemma w020079 {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) = w642562.w882505 M ^ (4 : ℤ) := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [w642562.w882505, ← w810138.w557246.w158689]; congr 1; push_cast; field_simp; norm_num

def w443216 (S : w300491 r) (o : w570889 r) : ℂ := (fun j => (v821038 o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (v821038 o j : ℂ)
lemma w349876 (S : w599178 r ℚ) (m : w892880 r) : w443216 (S.map (Rat.cast : ℚ → ℂ)) (some m) = w693447 S m := by
  simp only [w443216, w693447, v821038, Option.elim, dotProduct, mulVec, map_apply]; push_cast; rfl
lemma w305826 (S S' : w300491 r) (o : w570889 r) : w443216 (S + S') o = w443216 S o + w443216 S' o := by simp [w443216, add_mulVec]
lemma w633832 (c : ℂ) (S : w300491 r) (o : w570889 r) : w443216 (c • S) o = c * w443216 S o := by simp [w443216, smul_mulVec]
lemma w282966 (S : w300491 r) : w443216 S none = 0 := by simp [w443216, v821038, dotProduct]
lemma w811916 (l : w326116) (w747348 : w971503) (M : ℕ) {𝔲 : Sub r} (hu : w886607 𝔲) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {S : w300491 r}
    (hS : S ∈ w821985 ℂ 𝔲) (k : w247873 g r M) : w228282.co M (T + v394629 g S) k = w228282.co M T k * ex (w443216 S k.1 / 2) := by
  have w419095 : S.IsSymm := by
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (hu A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.w176739 g r).1 T hT
  obtain ⟨m, e1, e2, w694113, -⟩ := (l.w176739 g r).2.1 (v918804 T) hT.2 (w340883 T) _ (s.add w419095)
  rw [e S, (((w747348 g r).1 _ m).2.2.2 M k).1, (((w747348 g r).1 _ hT).2.2.2 M k).1, e1, e2, w694113, mul_assoc, ← w810138.w557246.w958366]
  congr 2
  rw [← add_div]; exact congrArg (· / 2) (w305826 _ _ _)
lemma w230366 {S : w599178 r ℚ} (h : S.IsSymm) (z : ∀ m, w693447 S m = 0) : S = 0 := by
  have d : ∀ i, S i i = 0 := fun i => by
    have := z ⟨(i, i), le_rfl⟩
    simpa [w693447, dotProduct, mulVec] using this
  have o : ∀ i j, i < j → S i j = 0 := fun i j w842588 => by
    have := z ⟨(i, j), w842588.le⟩
    have e : (fun k => if k = i ∨ k = j then (1 : ℚ) else 0) = Pi.single i 1 + Pi.single j 1 := by
      ext k
      by_cases a : k = i
      · subst a; simp [Pi.single_apply, w842588.ne]
      · by_cases b : k = j
        · subst b; simp [Pi.single_apply, a]
        · simp [Pi.single_apply, a, b]
    simp only [w693447, e, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, col_apply, d,
      Pi.add_apply, h.apply i j] at this
    linarith
  ext i j
  rcases lt_trichotomy i j with c | rfl | c
  exacts [o i j c, d i, (h.apply j i).trans (o j i c)]
lemma w477433 {𝔲 : Sub r} (hu : w886607 𝔲) : ∃ s : Finset (w892880 r), Function.Bijective fun (S : 𝔲) (m : s) => w693447 S.1 m.1 := by
  classical
  let f : w892880 r → Module.Dual ℚ 𝔲 := fun m =>
    { toFun := fun S => w693447 S.1 m
      map_add' := fun a b => by simp [w693447, add_mulVec]
      map_smul' := fun c a => by simp [w693447, smul_mulVec] }
  obtain ⟨κ, a, w465623, sp, li⟩ := exists_linearIndependent' ℚ f
  have : Fintype κ := Fintype.ofInjective a w465623
  let s := Finset.univ.image a
  let Φ : 𝔲 →ₗ[ℚ] s → ℚ := LinearMap.pi fun m => f m.1
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun S h => Subtype.ext (w230366 (hu _ S.2) fun m => by
    have : Submodule.span ℚ (Set.range (f ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℚ 𝔲 S) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact congrFun h ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [sp] at this
    exact this (Submodule.subset_span (Set.mem_range_self m)))
  refine ⟨s, inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_)).1 inj⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_image_of_injective _ w465623, ← Subspace.dual_finrank_eq]
  exact li.fintype_card_le_finrank

theorem w141235 (G : w486896) (l : w326116) (b : w920562) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c 𝒯)
    {𝔲 : Sub r} (D : v974137 g r M 𝔲) : ∃ n : ℕ, ∀ p ∈ w982834 g r, ∃ T ∈ w228282.v460018 (v482476 g 𝔲) p, w536022 M 𝔲 T ∧
      ∀ (k : w870640) [NumberField k], w642562.w882505 M ∈ k → (∀ i, w022064 (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (w022064 (w228282.co M T) i)) ∧ (w773707 k (w022064 (w228282.co M T))).ncard ≤ n := by
  classical
  have hu : w886607 𝔲 := D.symm
  have w841755 := b.w860498 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := w477433 hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ w821985 ℂ 𝔲, ∀ m', w443216 S (some m') = ∑ m : s, w443216 S (some m.1) * w693447 (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', w693447 (∑ m : s, w693447 A m.1 • e m).1 m' = ∑ m : s, w693447 A m.1 * w693447 (e m).1 m' := fun m' => by
        simp [w693447, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, w693447 A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, w693447 (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [w349876]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [w443216]
    | add x y _ _ a b => simp only [w305826, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [w633832, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × w892880 r, (w693447 (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : w570889 r => Polynomial.nthRootsFinset q (1 : ℂ)
  refine ⟨Ω.card, fun p hp => ?_⟩
  choose cc hc using (w841755.off p hp).2
  let t : s → ℂ := fun m => Complex.log (w228282.co M p (none, cc none) / w228282.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : w300491 r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ w821985 ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ w982834 g r, w228282.v460018 (v482476 g 𝔲) T = _ := fun T h => (((l.w556812 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have w377402 : p + v394629 g S ∈ w228282.v460018 (v482476 g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have w066308 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : w228282.co M (p + v394629 g S) (none, cc none) ≠ 0 := by
    rw [w811916 l b.hB1 M hu hp hS, w282966, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, w228282.co M (p + v394629 g S) (some m, cc (some m)) = w228282.co M (p + v394629 g S) (none, cc none) := fun m hm => by
    have : w443216 S (some m) = t ⟨m, hm⟩ := by
      have : w443216 S (some m) = ∑ a : s, t a * w443216 ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, w443216, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, w349876, show ∀ a : s, w693447 (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [w811916 l b.hB1 M hu hp hS, w811916 l b.hB1 M hu hp hS, w282966, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ w066308,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, w377402, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := w377402.1
  generalize p + v394629 g S = T at n0 n1 hk hT ⊢
  have sub : w773707 k (w022064 (w228282.co M T)) ⊆ (fun ω : w570889 r → ℂ => w022064 fun i : w247873 g r M => w228282.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, w391106⟩ := b.w094850 g r M hg.w441847.1 hg.w670872 σ (hσ _ (by rw [w810138.w882505, w020079 hg.w441847.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' w391106.2.1).1 (w958780 (D.v164908 hT)
      ((w606481 (w481614 D w391106)).trans (funext fun i => hσ _ (hk i))))
    have e2 := w606481 w391106
    rw [e1, w175206 (((w841755.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (w811916 l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (w443216 S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [w282966, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (w443216 S' (some m.1) * w693447 (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [w022064, n1 _ m.2, w282966, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (w693447 (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × w892880 r => (w693447 (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : w443216 S' (some m.1) = 2 * n := mul_left_cancel₀ w066308 (by linear_combination hn)
      have d : ((w693447 (e m).1 m' : ℚ) : ℂ) * (w693447 (e m).1 m').den = (w693447 (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (w693447 (e m).1 m')
      exact ⟨n * w * (w693447 (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * w443216 S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (w022064 (w228282.co M T) i) := (G.f.w948529 k.toSubfield (w810138.w557246.w089290 _ fun a h => w810138.w557246.w351632 k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
end w228282.w642562
