module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial

private def w678125 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : w237025 k A) (h : Monotone (w331577 F) ∧ (1 : A[X]) ∈ w331577 F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ w331577 F m → H ∈ w331577 F n →
        G * H ∈ w331577 F (m + n)) : w237025 k A[X] where
  level := w331577 F
  mono := h.1
  one_mem := h.2.1
  mul_mem := h.2.2 _ _ _ _

private theorem w225885 {A α : Type} [CommRing A] (f : α → List A) (l : List α) :
    w854020 (l.flatMap f) = (l.map fun x => w854020 (f x)).prod := by
  induction l with
  | nil => simp [w854020]
  | cons x l ih => simp_all [w854020]

private theorem w174727 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (L : List A) :
    (w854020 L).map f = w854020 (L.map f) := by
  simp [w854020, Polynomial.map_list_prod, Function.comp_def]

private theorem w417801 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := by
  rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]

private theorem w419820 {ι k : Type} [DecidableEq ι] [Field k]
    (r : ι × ι × ι × ι → k) (T : Finset ι) (i j l : ι) : w379305 r T i j l ≠ 0 := by
  unfold w379305
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    simpa using congrArg (coeff · 0) h

theorem w969654 : w134698 := by
  intro w873329 _ w686919 w107372 w808471 w572827 w728137 w462571 w328249 hsplit w256395 w003287 p _ k _ _ ι _ _ Ω F
    a K _ _ t H res ub Q n hinj hres hQ w108786 hL hG
  have hp : p.Prime := Fact.out
  set r := Fintype.card ι
  set N := n + (20 * r ^ 2 + 3) * p
  obtain ⟨hmono, -, hmul⟩ := w808471 k (Ω → k) F
  have hC := (w572827 k (Ω → k) F).2.1
  let w682469 := w678125 F (w808471 k (Ω → k) F)
  have w812538 : v978183 p (X - 1 : (Ω → k)[X]) 1 ∈ w331577 F p := by
    have h := (w572827 k (Ω → k) F).2.2.1 p _ ((w873329 p hp ℤ).2.2.2.2 1 1)
    rwa [← coe_mapRingHom, (w873329 p hp ℤ[X]).1, coe_mapRingHom, Polynomial.map_sub, map_X,
      map_C, map_one, C_1] at h
  have cross : ∀ (T A' : Finset ι) (i j : ι), A' ⊆ T → w289150 Q T i j → w355524 Q T A' i j →
      (fun ω => ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0)
        (H ω * aeval (t ω) (w199371 p (a j ω) - w199371 p (a i ω)))) ∈ F.level N := by
    intro T A' i j hA hch hap
    obtain ⟨G, w875819, w453590⟩ := hG T i j hch
    obtain ⟨hij, w941877, -, w660186, hout⟩ := hch
    let w365380 : ι × ι × ι × ι → Ω → k := fun q ω => w252216 (fun l => (a l ω).coeff 0) q
    let β : ι → Ω → k := fun l => w365380 (l, i, j, i)
    let P : (Ω → k)[X] := ∏ l ∈ A', (X - C (β l))
    let w472213 : (Ω → k)[X] := ∏ l ∈ A'ᶜ, w379305 w365380 T i j l
    let ν : ι → Ω → k := fun l =>
      ∏ l' ∈ A'ᶜ, if l' ∈ T then w365380 (j, i, l, l') else w365380 (l', i, l', l)
    let ev : Ω → (Ω → k) →+* k := fun ω => Pi.evalRingHom (fun _ => k) ω
    have w588767 : ∀ ω l, (w379305 w365380 T i j l).map (ev ω) =
        w379305 (w252216 fun l => (a l ω).coeff 0) T i j l :=
      fun ω l => (w003287 ι).1 _ _ (ev ω) w365380 T i j l
    have hβ : ∀ l ∈ A', β l ∈ F.level 1 := fun l hl => hQ _ (w660186 l (hA hl))
    have hQp : w472213 ∈ w331577 F (2 * r) := by
      have h := (w107372 k (Ω → k)[X] w682469).2.2 ι A'ᶜ _ (fun _ => 2)
        (fun l _ => (w003287 ι).2.2.2 k (Ω → k) F w365380 T i j l (fun h => hQ _ (w660186 l h))
          (fun h => hQ _ (hout l h)))
      refine hmono ?_ h
      simpa [mul_comm] using Finset.card_le_univ A'ᶜ
    have hν : ∀ l ∈ A', ν l ∈ F.level r := by
      intro l hl
      have h := (w107372 k (Ω → k) F).2.2 ι A'ᶜ
        (fun l' => if l' ∈ T then w365380 (j, i, l, l') else w365380 (l', i, l', l)) (fun _ => 1)
        (fun l' hl' => by
          rw [Finset.mem_compl] at hl'
          split_ifs with hT
          · exact hQ _ ((hap l hl).1 l' (Finset.mem_sdiff.2 ⟨hT, hl'⟩))
          · exact hQ _ ((hap l hl).2 l' hT))
      refine F.mono ?_ h
      simpa using Finset.card_le_univ A'ᶜ
    have w432456 : ∀ l ∈ A', ν l * w472213.eval (β l) = 1 := by
      intro l hl
      funext ω
      change ν l ω * ev ω (w472213.eval (β l)) = 1
      rw [← eval_map_apply, Polynomial.map_prod, eval_prod]
      simp only [ν, Finset.prod_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l' hl' => ?_
      rw [Finset.mem_compl] at hl'
      rw [w588767, mul_comm, apply_ite (fun f : Ω → k => f ω)]
      exact (w003287 ι).2.1 k _ T i j l l' (hinj ω) hij w941877 (by rintro rfl; exact hl' hl)
    obtain ⟨V, hV, hdvd⟩ := w728137 k (Ω → k) F ι A' β ν w472213 r (2 * r) r (Finset.card_le_univ _)
      hQp hν w432456
    obtain ⟨V', hV', w956047⟩ := w462571 p k (Ω → k) F P w472213 V _ _ hV hQp hdvd
    let W : (Ω → k)[X] :=
      C (fun ω => ub ω * w285178 p (a j ω - a i ω)) + C ub * v978183 p (X - 1) 1
    have hW : W ∈ w331577 F (2 * p) :=
      add_mem (hC _ _ (hL i j hij)) (two_mul p ▸ hmul _ _ _ _ (hC _ _ w108786) w812538)
    let w014574 : List (Ω → k) := A'.toList.flatMap fun l => List.replicate (p + 1) (β l)
    have w340532 : ∀ b ∈ w014574, b ∈ F.level 1 := by
      intro b hb
      obtain ⟨l, hl, hb⟩ := List.mem_flatMap.1 hb
      rw [List.eq_of_mem_replicate hb]
      exact hβ l (Finset.mem_toList.1 hl)
    have w659571 : w854020 w014574 = P ^ (p + 1) := by
      rw [w225885, ← Finset.prod_pow, ← Finset.prod_map_toList]
      simp [w854020, List.map_replicate, List.prod_replicate]
    have hPQ : w617463 w365380 T i j = P * w472213 := by
      rw [w617463, ← Finset.prod_mul_prod_compl A']
      congr 1
      exact Finset.prod_congr rfl fun l hl => ite_eq_left (hA hl)
    have w446516 := w328249.1 k (Ω → k) F w014574 (G * W * V') _ w340532
      (hmul _ _ _ _ (hmul _ _ _ _ w875819 hW) hV')
    have hle : n + 2 * p + 4 * p * (r * (2 * r + r) + 2 * r) ≤ N := by
      have h := Nat.mul_le_mul_right p (Nat.le_mul_self r)
      simp only [N]
      nlinarith [h]
    convert F.mono hle w446516 using 1
    funext ω
    have hρ : (a j ω).coeff 0 - (a i ω).coeff 0 ≠ 0 := sub_ne_zero.2 fun h => hij (hinj ω h).symm
    have hR' := w256395 k (K ω) ι (res ω) (t ω) (hres ω) (fun l => (a l ω).coeff 0) A'
      ((a i ω).coeff 0) _ (hinj ω).injOn hρ
    have w468745 := w453590 ω
    set ρ := (a j ω).coeff 0 - (a i ω).coeff 0 with w782590
    set x := (t ω - algebraMap k (K ω) ((a i ω).coeff 0)) / algebraMap k (K ω) ρ with hx
    set R' := ρ⁻¹ • ∑ l ∈ A', res ω ((a l ω).coeff 0) with w670018
    have w700191 : aeval (t ω) (w199371 p (a j ω) - w199371 p (a i ω)) =
        algebraMap k (K ω) ρ ^ p * (algebraMap k (K ω) (w285178 p (a j ω - a i ω)) +
          aeval x (v978183 p (X - 1 : k[X]) 1)) := by
      have h := w686919 p k (a i ω) (a j ω - a i ω) (by rwa [w417801])
      rw [add_sub_cancel, w417801, ← w782590] at h
      have hxt : aeval (t ω) (C ρ⁻¹ * (X - C ((a i ω).coeff 0))) = x := by
        simp [hx, div_eq_inv_mul, map_inv₀]
      rw [h, map_mul, aeval_C, map_add, aeval_C, aeval_comp, hxt, map_pow]
    have hΛ : w617463 (w252216 fun l => (a l ω).coeff 0) T i j =
        P.map (ev ω) * w472213.map (ev ω) := by
      rw [← Polynomial.map_mul, ← hPQ, w617463, w617463, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun l _ => (w588767 ω l).symm
    have w315338 : aeval x (P.map (ev ω)) * aeval x (w472213.map (ev ω)) ≠ 0 := by
      rw [← map_mul, ← hΛ]
      refine fun h => hR'.transcendental ⟨_, ?_, h⟩
      rw [w617463]
      exact Finset.prod_ne_zero_iff.2 fun l _ => w419820 _ T i j l
    obtain ⟨w407867, w759951⟩ := mul_ne_zero_iff.1 w315338
    have w493937 : ∀ c ∈ w014574.map (ev ω),
        c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι) := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
      rw [List.eq_of_mem_replicate hd]
      exact ⟨l, Finset.mem_toList.1 hl, rfl⟩
    have w290141 : ∀ c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι),
        ((w472213 ^ (p + 1)).map (ev ω)).eval c ≠ 0 := by
      rintro _ ⟨l, hl, rfl⟩
      have h : ν l ω * ev ω (w472213.eval (β l)) = 1 := congrFun (w432456 l hl) ω
      change ((w472213 ^ (p + 1)).map (ev ω)).eval (ev ω (β l)) ≠ 0
      rw [eval_map_apply, eval_pow, map_pow]
      exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one h)
    have w964681 : w854020 (w014574.map (ev ω)) ∣ 1 - V'.map (ev ω) * (w472213 ^ (p + 1)).map (ev ω) := by
      rw [← w174727, w659571, ← Polynomial.map_mul, ← Polynomial.map_one (ev ω),
        ← Polynomial.map_sub]
      exact Polynomial.map_dvd _ w956047
    have w720551 := hsplit k (K ω) R' x _ hR' (w014574.map (ev ω)) ((G * W).map (ev ω))
      (V'.map (ev ω)) ((w472213 ^ (p + 1)).map (ev ω)) w493937 w290141 w964681
    have w207235 : w516687 w014574 (G * W * V') ω =
        w516687 (w014574.map (ev ω)) ((G * W * V').map (ev ω)) :=
      w328249.2 _ _ (ev ω) w014574 _
    have w826260 : (v978183 p (X - 1 : (Ω → k)[X]) 1).map (ev ω) = v978183 p (X - 1) 1 := by
      rw [← coe_mapRingHom, (w873329 p hp _).1, map_sub, map_one, coe_mapRingHom, map_X]
    have hWx : aeval x (W.map (ev ω)) = algebraMap k (K ω) (ub ω * w285178 p (a j ω - a i ω)) +
        algebraMap k (K ω) (ub ω) * aeval x (v978183 p (X - 1 : k[X]) 1) := by
      simp only [W, Polynomial.map_add, Polynomial.map_mul, map_C, w826260, map_add, map_mul,
        aeval_C, ev, Pi.evalRingHom_apply]
    have w569271 : ∀ Z, R' (algebraMap k (K ω) (ub ω * ρ) * Z) =
        ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0) Z := by
      intro Z
      rw [← Algebra.smul_def, map_smul]
      simp only [w670018, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      field_simp
    rw [w207235, Polynomial.map_mul, ← w720551, ← w569271]
    congr 1
    rw [w700191, Polynomial.map_mul, map_mul (aeval x), hWx, ← w174727, w659571,
      Polynomial.map_pow, Polynomial.map_pow, map_pow (aeval x), map_pow (aeval x), ← w468745, hΛ,
      map_mul (aeval x)]
    simp only [map_mul, mul_pow]
    field_simp
    ring
  intro T i hT
  induction hT with
  | leaf i =>
    convert (F.level N).zero_mem using 1
    funext ω
    simp
  | @node T A' i j hA _ _ hch hap _ _ ih₁ ih₂ =>
    convert add_mem (add_mem ih₁ ih₂) (cross T A' i j hA hch hap) using 1
    funext ω
    simp only [Pi.add_apply, ← mul_add]
    rw [← Finset.sum_sdiff hA, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← map_add, ← mul_add, ← map_add, sub_add_sub_cancel]

end w439130.w250134.v370472
