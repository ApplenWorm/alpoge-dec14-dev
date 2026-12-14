import P.M21839

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w810138.w557246 w228282.w642562
open w810138.w527224 (v574918 v657442 v458770 v229546 w911996 w977481 v785893)
variable {g r : ℕ}

lemma w721594 {G N : ℕ} {A B : v460876 G ℤ} : w217070 N A B ↔
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]; rfl
lemma w365414 {G N : ℕ} {a : v460876 G ℤ} (h : w217070 N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) (x y : v574918 G) :
    ∃ n, v657442 (a *ᵥ x) (a *ᵥ y) = v657442 x y + N * n := by
  obtain ⟨C, hC⟩ := w343131.1 h
  refine ⟨x ⬝ᵥ C *ᵥ y, ?_⟩
  rw [v657442, v657442, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hC, add_mulVec,
    dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma w921945 {G N : ℕ} {a : v460876 G ℤ} (h : w217070 N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) : ∃ a', w217070 N (a * a') 1 := by
  refine ⟨-(J (Fin G) ℤ * aᵀ * J (Fin G) ℤ), ?_⟩
  rw [w721594, map_mul, map_one, mul_eq_one_comm, ← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul,
    ← mul_assoc aᵀ, w721594.1 h, ← map_mul, J_squared, map_neg, map_one, neg_neg]
lemma w808056 (a : v460876 (g + r) ℤ) (c : v574918 g) : pp (a *ᵥ v504839 c) = w769232 a *ᵥ c := by
  ext i
  change ∑ j, a (w694113 g r (.inl i)) j * v504839 c j = ∑ j, w769232 a i j * c j
  rw [← (w694113 g r).sum_comp, Fintype.sum_sum_type]
  simp only [v504839, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases i with i | i <;> rcases j with j | j <;> rfl
lemma w673965 {κ : Type} {n : ℤ} {x : κ → ℤ} (h : ∀ i, n ∣ x i) : ∃ z, x = n • z := by
  choose z hz using h
  exact ⟨z, funext hz⟩

section
variable {L : ℕ} {a : v460876 (g + r) ℤ}
lemma w077370 (h : v139598 L a) (x : v574918 (g + r)) : wt (a *ᵥ x) = wt x := by
  ext j
  change a (.inr (Fin.natAdd g j)) ⬝ᵥ x = x (.inr (Fin.natAdd g j))
  rw [(h.2.2 j).1, single_one_dotProduct]
lemma w054267 (h : v139598 L a) (j : Fin r) (i : w613553 (g + r)) : ((32 * L ^ 2 : ℕ) : ℤ) ∣ (a *ᵥ low ℤ g j - low ℤ g j) i := by
  obtain ⟨a', ha⟩ := w921945 h.2.1
  obtain ⟨C, hC⟩ := w343131.1 ha
  refine w720466 (fun z => ?_) i
  have e : z = a *ᵥ (a' *ᵥ z) - ((32 * L ^ 2 : ℕ) : ℤ) • C *ᵥ z := by
    rw [mulVec_mulVec, hC, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := w365414 h.2.1 (a' *ᵥ z) (low ℤ g j)
  have t : v657442 (a *ᵥ (a' *ᵥ z)) (low ℤ g j) = v657442 (a' *ᵥ z) (low ℤ g j) := by
    simp only [w085235, w077370 h, w361567, w765333, w114438, dotProduct_zero]
  rw [e, w196417, w792386, hn, t, w404260, add_sub_cancel_left]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
lemma w252406 (h : v139598 L a) (x : v574918 (g + r)) (i : w613553 g) : (16 : ℤ) ∣ pp (a *ᵥ x - x) i := by
  have : a *ᵥ x - x = (a - 1) *ᵥ x := by rw [sub_mulVec, one_mulVec]
  rw [this]
  change (16 : ℤ) ∣ ∑ j, (a - 1) (w694113 g r (.inl i)) j * x j
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
  obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j
  · refine dvd_trans (by norm_num) ((h.1 i j).trans (dvd_of_eq ?_))
    simp only [Matrix.sub_apply, one_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    rcases i with i | i <;> rcases j with j | j <;> rfl
  · refine dvd_trans ⟨2 * L ^ 2, by push_cast; ring⟩ ((w054267 h j (w694113 g r (.inl i))).trans (dvd_of_eq ?_))
    simp [w161786]
  · rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero]; exact (h.2.2 j).2 i
lemma w983166 {x : v574918 (g + r)} : w720778 L x ↔ ∃ (o : w570889 r) (μ : ℤ), |μ| ≤ L ∧ wt x = (4 * μ) • w569478 o := by
  constructor
  · rintro ⟨a, ⟨o, μ, h1, h2⟩, h3⟩
    refine ⟨o, μ, h1, funext fun j => (h3 j).trans ?_⟩
    have := h2 j
    rw [← w742841] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 1; exact_mod_cast this
  · rintro ⟨o, μ, h1, h2⟩
    have e : ∀ j, w784294 g (μ • w569478 o) (.inr (Fin.natAdd g j)) = μ * w569478 o j := fun j => congrFun (w832776 (g := g) (μ • w569478 o)) j
    exact ⟨w784294 g (μ • w569478 o), ⟨o, μ, h1, fun j => by rw [e, ← w742841]; push_cast; rfl⟩, fun j => by
      rw [e, ← mul_assoc]; exact congrFun h2 j⟩
lemma w384593 {x y : v574918 (g + r)} (h : w720778 L x) (e : wt y = wt x) : w720778 L y := w983166.2 (e ▸ w983166.1 h)
lemma w323760 {x : v574918 (g + r)} (e : wt x = 0) : w720778 L x := w983166.2 ⟨none, 0, by simp, by simp [e]⟩
lemma w053399 {F : Type} [Field F] {ζ : ℤ → F} {u : v574918 (g + r) → F} (S : w943200 (2 * L) ζ u) (h : v139598 L a) (y : v574918 (g + r))
    (c : v574918 g) : u (a *ᵥ (v504839 ((L : ℤ) • c) + y)) = ζ (v657442 (v504839 ((L : ℤ) • c)) y) * w310518 ζ u (a *ᵥ y) ((L : ℤ) • c) := by
  obtain ⟨C, hC⟩ := w343131.1 h.1
  obtain ⟨n, hn⟩ := w365414 h.2.1 (v504839 ((L : ℤ) • c)) y
  have p : pp (a *ᵥ v504839 ((L : ℤ) • c) - v504839 ((L : ℤ) • c)) = (4 * (2 * L) : ℤ) • (4 : ℤ) • C *ᵥ c := by
    rw [map_sub, w808056, w542247, hC, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul]; push_cast; module
  have := S.v233583 (v504839 ((L : ℤ) • c) + a *ᵥ y) _ p (by rw [map_sub, w077370 h, sub_self])
  rw [w142327, w727366, p, w196417, hn] at this
  rw [mulVec_add, w310518, ← mul_assoc, ← S.pure.w647501, w640286 (v504839 _) (a *ᵥ y)]
  refine Eq.trans (by congr 1; module) (this.trans ?_)
  congr 1
  refine w889756 S.pure (v657442 (C *ᵥ c) c + n) ?_
  rw [w404260, w404260, w732171]; push_cast; ring
end

theorem w796695 (H : w055004) : w085977 := by
  intro g r M L c₀ hM hL T hT κ O a b v1 w259103 G ha hb e
  obtain ⟨w910977, w479769⟩ := w613763 O.valuation (w628849 _ M) (w628849 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  have w450000 : k ≠ 0 := by rintro rfl; simp [hk] at w910977
  have w763331 : L ≠ 0 := hL.pos.ne'
  have v2 : O.valuation 2 = 1 := (w613763 O.valuation (by simpa using w628849 O.valuation 2) (w628849 _ (2 * k)) (by
    rw [← w910977, hk]; congr 1; push_cast; ring)).1
  obtain ⟨S, -⟩ := w962776 H w763331 hT (w863019 G)
  have ga := w129288 H hT hk w450000 v2 G w763331
  have hP := w179581 w763331
  generalize w204465 L c₀ T = u at e S ga ⊢
  generalize w977481 (2 * L) = ζ at S hP
  generalize O.valuation = v at *
  have z := w522322 v S.pure (by omega)
  have w809109 : IsCoprime (L : ℤ) 2 := by obtain ⟨k, hk⟩ := hL; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have w905775 : IsCoprime (L : ℤ) 4 := by simpa using w809109.pow_right (n := 2)
  have w349820 : IsCoprime (L : ℤ) 16 := by simpa using w809109.pow_right (n := 4)
  have w579066 : ∀ x, wt (a *ᵥ x - b *ᵥ x) = 0 := fun x => by rw [map_sub, w077370 ha, w077370 hb, sub_self]
  have s1 : ∀ x, w720778 L x → ∀ i, (L : ℤ) ∣ pp (a *ᵥ x - b *ᵥ x) i := fun x hx => by
    let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (z n).le⟩
    let u' : v574918 (g + r) → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
    have S' : w943200 (2 * L) ζ' u' := w943200.v663963 v.valuationSubring.subtype Subtype.val_injective S
    let ρ := IsLocalRing.residue v.valuationSubring
    have S'' := S'.map ρ
    refine w825863 L hL S'' (fun a => ?_) (fun c => ?_) (fun n hn => hP n ?_) (w579066 x) (κ := ρ ⟨κ, w259103.le⟩) fun c => ?_
    · obtain ⟨m, hm⟩ := (ga a).2
      exact ⟨m, fun c => ((w021514 v _).1 c).ne hm⟩
    · have : ρ 2 = 0 := by rw [map_ofNat]; exact c
      exact ((w021514 v _).1 this).ne v2
    · refine w233758 v w479769 ?_ ((w021514 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
      rw [← w348825 S.pure, ← w528485 S.pure n]; congr 1; ring
    · refine mul_left_cancel₀ (w153704 S''.pure (v657442 (v504839 ((L : ℤ) • c)) x)).ne_zero ?_
      rw [mul_left_comm, ← w053399 S'' ha, ← w053399 S'' hb, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact (w021514 v _).2 (e _ (w384593 hx (by simp)))
  have s2 : ∀ x, w720778 L x → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (16 * L : ℤ) • n := fun x hx => w673965 fun i =>
    w349820.symm.mul_dvd (by
      have := dvd_sub (w252406 ha x i) (w252406 hb x i)
      rwa [← Pi.sub_apply, ← map_sub, sub_sub_sub_cancel_right] at this) (s1 x hx i)
  have w624511 : ∀ x, w720778 L x → u (a *ᵥ x) = ζ (v657442 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) * u (b *ᵥ x) := fun x hx => by
    obtain ⟨n, hn⟩ := s2 x hx
    rw [← S.v233583 (b *ᵥ x) ((2 : ℤ) • n) (by rw [hn]; module) (w579066 x), add_sub_cancel]
  have w419095 : ∀ x y, ∃ n : ℤ, v657442 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = v657442 (a *ᵥ y - b *ᵥ y) (b *ᵥ x) -
      v657442 (pp (a *ᵥ x - b *ᵥ x)) (pp (a *ᵥ y - b *ᵥ y)) + 32 * L ^ 2 * n := fun x y => by
    obtain ⟨n, hn⟩ := w365414 ha.2.1 x y
    obtain ⟨n', hn'⟩ := w365414 hb.2.1 x y
    have t := w085235 (a *ᵥ x - b *ᵥ x) (a *ᵥ y - b *ᵥ y)
    rw [w579066, w579066, zero_dotProduct, dotProduct_zero, sub_zero, add_zero] at t
    refine ⟨n - n', ?_⟩
    rw [← t]
    simp only [w196417, w792386, w640286 (b *ᵥ x) (a *ᵥ y), w640286 (b *ᵥ x) (b *ᵥ y), hn, hn']
    push_cast; ring
  have pr : ∀ x y, wt y = 0 → v657442 (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = v657442 (pp (a *ᵥ x - b *ᵥ x)) (pp (b *ᵥ y)) := fun x y hy => by
    rw [w085235, w579066, w077370 hb, hy, zero_dotProduct, dotProduct_zero, sub_zero, add_zero]
  have w886459 : ∀ x, w720778 L x → v (ζ (v657442 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) - κ) < 1 := fun x hx => by
    obtain ⟨m, hm⟩ := (ga (b *ᵥ x)).2
    have hx' : w720778 L (x + (2 * L : ℤ) • v504839 m) := w384593 hx (by rw [map_add, map_smul, w642741, smul_zero, add_zero])
    have := e _ hx'
    obtain ⟨n, hn⟩ := w673965 (w252406 hb (v504839 m))
    have u1 : v (u (b *ᵥ (x + (2 * L : ℤ) • v504839 m))) = 1 := by
      have := S.v233583 (b *ᵥ x + (2 * L : ℤ) • v504839 m) (d := (2 * L : ℤ) • (b *ᵥ v504839 m - v504839 m)) ((4 : ℤ) • n)
        (by rw [map_smul, hn]; module) (by rw [map_smul, map_sub, w077370 hb, sub_self, smul_zero])
      rw [mulVec_add, mulVec_smul, show b *ᵥ x + (2 * L : ℤ) • b *ᵥ v504839 m =
        b *ᵥ x + (2 * L : ℤ) • v504839 m + (2 * L : ℤ) • (b *ᵥ v504839 m - v504839 m) by module, this, map_mul, z, hm, one_mul]
    rw [w624511 _ hx', ← sub_mul, map_mul, u1, mul_one] at this
    obtain ⟨n1, h1⟩ := s2 x hx
    obtain ⟨w570428, h2⟩ := s2 (v504839 m) (w323760 (w642741 m))
    obtain ⟨w074350, h3⟩ := w419095 (v504839 m) x
    have p1 := pr x (v504839 m) (w642741 m)
    have p2 := pr (v504839 m) (v504839 m) (w642741 m)
    rw [h1, w404260] at p1
    rw [h2, w404260] at p2
    rw [p1, h1, h2, w404260, w732171] at h3
    rwa [w889756 S.pure (b := v657442 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) (2 * v657442 n1 (pp (b *ᵥ v504839 m)) - 16 * L * v657442 w570428 n1 + 2 * L * w074350 +
      2 * L * v657442 w570428 (pp (b *ᵥ v504839 m))) (by
        rw [show a *ᵥ (x + (2 * L : ℤ) • v504839 m) - b *ᵥ (x + (2 * L : ℤ) • v504839 m) =
          a *ᵥ x - b *ᵥ x + (2 * L : ℤ) • (a *ᵥ v504839 m - b *ᵥ v504839 m) by simp only [mulVec_add, mulVec_smul]; module,
          mulVec_add, mulVec_smul]
        simp only [w549792, w142327, w404260, w732171, p1, p2, h3]; ring)] at this
  have w525533 : v (κ - 1) < 1 := by
    have := w886459 0 (w323760 (map_zero _))
    rwa [mulVec_zero (A := b), w114438, S.pure.z0, Valuation.map_sub_swap] at this
  have w407511 : ∀ x, w720778 L x → ζ (v657442 (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) = 1 := fun x hx =>
    w233758 v (n := 2 ^ 5 * L ^ 2) (by push_cast; rw [show (32 : ℂ) = 2 ^ 5 by norm_num]; simp [v2, w479769])
      (by rw [← w348825 S.pure, ← w528485 S.pure (v657442 (a *ᵥ x - b *ᵥ x) (b *ᵥ x))]; congr 1; push_cast; ring)
      (by rw [← sub_add_sub_cancel _ κ]; exact v.map_add_lt (w886459 x hx) w525533)
  refine ⟨?_, fun ⟨n, hn⟩ x hx => ?_⟩
  swap
  · rw [w233758 v (n := (M * L) ^ n) (by push_cast; rw [map_pow, v1, one_pow]) hn w525533, w624511 x hx, w407511 x hx]
  have L1 : |(1 : ℤ)| ≤ L := by rw [abs_one]; omega
  have t1 : ∀ o x, wt x = w569478 o → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (L : ℤ) • n := fun o x hx => w673965 fun i => by
    have := s1 ((4 : ℤ) • x) (w983166.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩) i
    rw [mulVec_smul, mulVec_smul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul] at this
    exact w905775.dvd_of_dvd_mul_left this
  have t2 : ∀ o x, wt x = w569478 o → (L : ℤ) ∣ v657442 (a *ᵥ x - b *ᵥ x) (b *ᵥ x) := fun o x hx => hP _ (by
    have := w407511 ((4 : ℤ) • x) (w983166.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩)
    rw [mulVec_smul, mulVec_smul, ← smul_sub, w404260, w732171] at this
    rw [← w029762 S.pure this (2 * L)]; congr 1; ring)
  have bas : ∀ p : w613553 (g + r), wt (Pi.single p 1) = 0 ∨ ∃ j, p = w694113 g r (.inr (.inr j)) ∧
      wt (Pi.single p 1) = Pi.single j 1 := fun p => by
    obtain ⟨p | p | p, rfl⟩ := (w694113 g r).surjective p
    · exact .inl (by ext j; simp [wt])
    · exact .inl (by ext j; simp [wt])
    · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  intro i p
  have col : (a - b) i p = (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) i := by simp
  rw [col]
  obtain ⟨o, ho⟩ : ∃ o, wt (Pi.single p 1 : v574918 (g + r)) = w569478 o := by
    rcases bas p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := w591638 j; exact ⟨o, h.trans e.symm⟩
  obtain ⟨n, hn⟩ := t1 o _ ho
  obtain ⟨i | j | j, rfl⟩ := (w694113 g r).surjective i
  · exact ⟨n i, congrFun hn i⟩
  swap
  · exact ⟨0, (congrFun (w579066 _) j).trans (mul_zero _).symm⟩
  obtain ⟨o', ho'⟩ := w591638 j
  have w961203 : wt (w784294 g (w569478 o')) = w569478 o' := w832776 _
  have lo : (L : ℤ) ∣ v657442 (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) (b *ᵥ w784294 g (w569478 o')) := by
    by_cases c : wt (Pi.single p 1 : v574918 (g + r)) = w569478 o'
    · have := t2 o' _ c
      rw [w085235, w579066, w077370 hb, hn, w404260, zero_dotProduct] at this ⊢
      rw [c] at this; rw [w961203]
      exact dvd_add (dvd_mul_right _ _) ((dvd_add_right (dvd_mul_right _ _)).1 this)
    obtain ⟨w696705, h''⟩ : ∃ w696705, wt (Pi.single p 1 + w784294 g (w569478 o')) = w569478 w696705 := by
      rw [map_add, w961203]
      rcases bas p with h | ⟨j', -, h⟩
      · exact ⟨o', by rw [h, zero_add]⟩
      · obtain ⟨o, e⟩ := w280999 (i := j') (i' := j) (by rintro rfl; exact c (h.trans ho'.symm))
        exact ⟨o, by rw [h, ho', e]⟩
    obtain ⟨w087246, h1⟩ := t2 _ _ h''
    obtain ⟨w105579, h2⟩ := t2 _ _ ho
    obtain ⟨w358612, h3⟩ := t2 _ _ w961203
    obtain ⟨w862949, h4⟩ := w419095 (w784294 g (w569478 o')) (Pi.single p 1)
    rw [hn, w732171] at h4
    rw [mulVec_add, mulVec_add, add_sub_add_comm, w549792, w142327, w142327, h2, h3, h4] at h1
    exact w809109.dvd_of_dvd_mul_left ⟨w087246 - w105579 - w358612 + v657442 (pp (a *ᵥ w784294 g (w569478 o') - b *ᵥ w784294 g (w569478 o'))) n - 32 * L * w862949,
      by linear_combination h1⟩
  rw [w085235, w579066, w077370 hb, hn, w404260, zero_dotProduct, w961203, ho', dotProduct_single_one, zero_sub] at lo
  exact dvd_neg.1 ((dvd_add_right (dvd_mul_right _ _)).1 lo)

end w228282.w557246
