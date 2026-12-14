import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w478719

theorem w265423 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Fin 4 → R) :
    f (w016495 u) = w016495 (f ∘ u) := by
  simp only [w016495, w324735, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem w541210 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    w016495 (c • u) = c ^ 8 * w016495 u := by
  simp only [w016495, w324735, Pi.smul_apply, smul_eq_mul]
  ring

theorem w641333 {F : Type} [Field F] [CharZero F] (j : Fin 3) :
    {r : F | w016495 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ v137121 j) = 0}.Finite := by
  let V : Fin 4 → Polynomial F := ![Polynomial.C 2, -1, Polynomial.X, -1 - Polynomial.X]
  let p : Polynomial F := w016495 (V ∘ v137121 j)
  have w000881 : ∀ r : F, p.eval r = w016495 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ v137121 j) := by
    intro r
    have h := w265423 (Polynomial.evalRingHom r) (V ∘ v137121 j)
    rw [Polynomial.coe_evalRingHom] at h
    rw [h]
    congr 1
    funext i
    simp only [Function.comp_apply]
    generalize v137121 j i = k
    fin_cases k <;> simp [V]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := w000881 1
    rw [h0, Polynomial.eval_zero] at h1
    fin_cases j <;> norm_num [w016495, w324735, v137121, Equiv.swap_apply_def] at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun r hr => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, w000881] at hr ⊢
  exact hr

theorem v983619 {α : Type} (s : Set α) (hs : s.Finite) (f : α → ℝ) :
    ∃ M : ℝ, ∀ x ∈ s, f x ≤ M := by
  obtain ⟨M, hM⟩ := (hs.image f).bddAbove
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

theorem w611502 {F : Type} [Field F] [NumberField F] (a : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ (a i / a j) ≤ logHeight a := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![a i, a j] = a ∘ ![i, j] := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

theorem w763060 {F : Type} [Field F] [NumberField F]
    (T : Set (Projectivization F (Fin 4 → F))) (B : ℝ)
    (h : ∀ P ∈ T, ∀ i j, logHeight₁ ((P.rep i / P.rep j) ^ 8) ≤ B) : T.Finite := by
  have hR := NumberField.finite_setOfPred_logHeight₁_le F (B / 8)
  have hI : Set.InjOn (fun P : Projectivization F (Fin 4 → F) => fun i j => P.rep i / P.rep j)
      T := by
    intro P _ Q _ hPQ
    obtain ⟨k, hk⟩ : ∃ k, P.rep k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact P.rep_nonzero (funext hc)
    have e : ∀ i, P.rep i / P.rep k = Q.rep i / Q.rep k := fun i => congrFun (congrFun hPQ i) k
    have hk' : Q.rep k ≠ 0 := by
      intro h0
      have h1 := e k
      rw [div_self hk, h0, div_zero] at h1
      exact one_ne_zero h1
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep k / Q.rep k, funext fun i => ?_⟩
    have h1 := e i
    rw [div_eq_div_iff hk hk'] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hk']
    linear_combination -h1
  have hfin : (Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 =>
      {x : F | logHeight₁ x ≤ B / 8}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hR
  refine Set.Finite.of_finite_image (hfin.subset ?_) hI
  rintro _ ⟨P, hP, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro i j
  have h1 := h P hP i j
  rw [logHeight₁_pow] at h1
  push_cast at h1
  linarith


def v014580 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (w : F) : Prop :=
  ∃ n : ℤ, v.valuation F w = WithZero.exp (8 * n)

def w681288 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (w : F) :
    Prop :=
  ∀ v ∉ S, w = 0 ∨ v014580 v w

theorem w258801 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : v014580 v (x ^ 8) := by
  obtain ⟨k, hk⟩ := w439130.w559789.Field.w881496.w509790 v hx
  refine ⟨k, ?_⟩
  rw [map_pow, hk, ← WithZero.exp_nsmul, nsmul_eq_mul]
  norm_cast

theorem w676029 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w : F}
    (h : v014580 v w) : v014580 v (-w) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [Valuation.map_neg, hn]⟩

theorem w718426 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w w' : F}
    (h : v014580 v w) (h' : v014580 v w') : v014580 v (w / w') := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n - m, ?_⟩
  rw [map_div₀, hn, hm, ← WithZero.exp_sub]
  congr 1
  ring

theorem w357929 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (x : F) :
    w681288 S (x ^ 8) := by
  intro v _
  by_cases hx : x = 0
  · left
    rw [hx]
    ring
  · exact Or.inr (w258801 v hx)

theorem w954583 {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} {w : F}
    (h : w681288 S w) : w681288 S (-w) := by
  intro v w573381
  rcases h v w573381 with h0 | h0
  · left
    rw [h0, neg_zero]
  · exact Or.inr (w676029 h0)

theorem w307701 {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) {w : F} (h : w681288 S w) : w681288 S (2 * w) := by
  intro v w573381
  rcases h v w573381 with h0 | ⟨n, hn⟩
  · left
    rw [h0, mul_zero]
  · exact Or.inr ⟨n, by rw [map_mul, h2 v w573381, one_mul, hn]⟩

theorem w319606 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (a : Fin 4 → F) (h : ∀ i, w681288 S (a i)) : v359527 S a := by
  intro v w573381 k hk i
  rw [map_div₀]
  rcases h i v w573381 with h0 | ⟨n, hn⟩
  · right
    rw [h0, map_zero, zero_div]
    exact zero_le
  rcases h k v w573381 with h0 | ⟨m, hm⟩
  · right
    rw [h0, map_zero, div_zero]
    exact zero_le
  have hle := hk i
  rw [hn, hm, WithZero.exp_le_exp] at hle
  rw [hn, hm, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le hle with he | hlt
  · left
    rw [he, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem w869408 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (w573381 : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (g q : F) (hg : g ≠ 0) (hq : v014580 v q)
    (h : g ^ 2 = -32 * q) : False := by
  obtain ⟨m, hm⟩ := w439130.w559789.Field.w881496.w509790 v hg
  obtain ⟨n, hn⟩ := hq
  have h32 : (-32 : F) = -(2 ^ 5) := by norm_num
  have h1 := congrArg (fun w => v.valuation F w) h
  rw [map_pow, map_mul, h32, Valuation.map_neg, map_pow, w573381, hm, hn, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  omega

theorem w042391 {F : Type} [Field F] [NumberField F] (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (h1 : logHeight₁ (c / b) ≤ B) (h2 : logHeight₁ (d / b) ≤ B) (x y : F)
    (hx : x = b ∨ x = c ∨ x = d) (hy : y = b ∨ y = c ∨ y = d) : logHeight₁ (x / y) ≤ 2 * B := by
  have hinv : ∀ s t : F, logHeight₁ (s / t) = logHeight₁ (t / s) := fun s t => by
    rw [← inv_div, logHeight₁_inv]
  have hcd : logHeight₁ (c / d) ≤ 2 * B := by
    have e : c / d = (c / b) * (d / b)⁻¹ := by field_simp
    rw [e]
    have := logHeight₁_mul_le (c / b) (d / b)⁻¹
    rw [logHeight₁_inv] at this
    linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | (rw [div_self (by assumption), logHeight₁_one]; linarith)
    | linarith
    | (rw [hinv]; linarith)


theorem w209388 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ)
    (hA : ∀ a : Fin 4 → F, v774258 a → v359527 S a → w978455 a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, w016495 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ v137121 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : b + c + d = 0) (w510568 : b + c ≠ 0)
    (w381581 : b + d ≠ 0) (w821038 : w681288 S b) (w127315 : w681288 S c) (wd : w681288 S d) :
    logHeight₁ (c / b) ≤ B ∧ logHeight₁ (d / b) ≤ B := by
  have hdb : d / b = -1 - c / b := by
    field_simp
    linear_combination hs
  rw [hdb]
  by_cases hq : c = -2 * b ∨ c = b ∨ d = -2 * b ∨ d = b
  · apply hR
    rcases hq with h | h | h | h
    · right; left
      rw [h]
      field_simp
    · left
      rw [h, div_self hb]
    · left
      have e : c = b := by linear_combination hs - h
      rw [e, div_self hb]
    · right; left
      have e : c = -2 * b := by linear_combination hs - h
      rw [e]
      field_simp
  push Not at hq
  obtain ⟨w087246, w105579, w358612, w862949⟩ := hq
  let a : Fin 4 → F := ![2 * b, -b, c, d]
  have hP : v774258 a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      show 2 * b + -b + c + d = 0
      linear_combination hs
    · intro i
      fin_cases i
      exacts [mul_ne_zero two_ne_zero hb, neg_ne_zero.2 hb, hc, hd]
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | (intro h
           simp [a] at h
           first
             | exact hb (by linear_combination h)
             | exact w087246 (by linear_combination h)
             | exact w105579 (by linear_combination h)
             | exact w358612 (by linear_combination h)
             | exact w862949 (by linear_combination h)
             | exact hb (by linear_combination -h)
             | exact w087246 (by linear_combination -h)
             | exact w105579 (by linear_combination -h)
             | exact w358612 (by linear_combination -h)
             | exact w862949 (by linear_combination -h)
             | exact hb (by linear_combination hs - h)
)
  have hF : v359527 S a := by
    refine w319606 S a fun i => ?_
    fin_cases i
    exacts [w307701 h2 w821038, w954583 w821038, w127315, wd]
  rcases hA a hP hF with ⟨j, hj⟩ | hh
  · apply hR
    right; right
    refine ⟨j, ?_⟩
    let V : Fin 4 → F := ![2, -1, c / b, -1 - c / b]
    have hav : a = b • V := by
      funext i
      fin_cases i
      · show 2 * b = b * 2
        ring
      · show -b = b * -1
        ring
      · show c = b * (c / b)
        field_simp
      · show d = b * (-1 - c / b)
        field_simp
        linear_combination hs
    rw [hav] at hj
    have e : w016495 ((b • V) ∘ v137121 j) = b ^ 8 * w016495 (V ∘ v137121 j) :=
      w541210 b (V ∘ v137121 j)
    rw [e] at hj
    exact (mul_eq_zero.1 hj).resolve_left (pow_ne_zero 8 hb)
  · rw [← hdb]
    have e1 : logHeight₁ (c / b) = logHeight₁ (a 2 / a 1) := by
      show _ = logHeight₁ (c / -b)
      rw [div_neg, logHeight₁_neg]
    have e2 : logHeight₁ (d / b) = logHeight₁ (a 3 / a 1) := by
      show _ = logHeight₁ (d / -b)
      rw [div_neg, logHeight₁_neg]
    rw [e1, e2]
    exact ⟨(w611502 a 2 1).trans hh, (w611502 a 3 1).trans hh⟩

theorem w879437 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ a : Fin 4 → F, v774258 a → v359527 S a → w978455 a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, w016495 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ v137121 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (a : Fin 4 → F) (z : Fin 4) (hz : a z = 0) (hs : ∑ i, a i = 0)
    (hp : ∀ i j, i ≠ j → a i + a j ≠ 0) (hw : ∀ i, w681288 S (a i)) :
    ∀ i j, logHeight₁ (a i / a j) ≤ 2 * B := by
  have w713276 : ∀ k, k ≠ z → a k ≠ 0 := fun k hk h => hp z k (Ne.symm hk) (by rw [hz, h, add_zero])
  rw [Fin.sum_univ_four] at hs
  have key : ∀ b c d : Fin 4, b ≠ z → c ≠ z → d ≠ z → a b + a c + a d = 0 → b ≠ c → b ≠ d →
      ∀ i j, (i = z ∨ i = b ∨ i = c ∨ i = d) → (j = z ∨ j = b ∨ j = c ∨ j = d) →
      logHeight₁ (a i / a j) ≤ 2 * B := by
    intro b c d hb hc hd w874173 hbc w700477 i j hi hj
    obtain ⟨h1, w860464⟩ := w209388 S h2 B hA hR (a b) (a c) (a d) (w713276 b hb) (w713276 c hc) (w713276 d hd) w874173
      (hp b c hbc) (hp b d w700477) (hw b) (hw c) (hw d)
    rcases hi with rfl | hi
    · rw [hz, zero_div, logHeight₁_zero]
      linarith
    rcases hj with rfl | hj
    · rw [hz, div_zero, logHeight₁_zero]
      linarith
    exact w042391 (a b) (a c) (a d) (w713276 b hb) (w713276 c hc) (w713276 d hd) B hB h1 w860464 (a i) (a j)
      (by rcases hi with rfl | rfl | rfl <;> simp) (by rcases hj with rfl | rfl | rfl <;> simp)
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  obtain rfl | rfl | rfl | rfl := h4 z
  · exact key 1 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)

theorem w802718 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (w573381 : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hE : ∀ i, v014580 v (a i)) (hs : ∑ i, a i = 0) (j : Fin 3) (hj : w016495 (a ∘ v137121 j) = 0) :
    ∃ u : Fin 4 → F, (u 3 = -32 ∧ ∑ i, u i = 0 ∧ w016495 u = 0 ∧ u ∉ v477196 '' w686491 F) ∧
      ∀ i k, a i / a k = u (v137121 j i) / u (v137121 j k) := by
  have hσ : ∀ i, v137121 j (v137121 j i) = i := fun i => Equiv.swap_apply_self _ _ _
  set σ := v137121 j
  set c : F := -32 / a (σ 3) with w839225
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (ha _)
  have hu : ∀ i, (c • (a ∘ σ)) i = c * a (σ i) := fun i => rfl
  refine ⟨c • (a ∘ σ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu, w839225]
    field_simp [ha (σ 3)]
  · simp only [hu, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ a, hs, mul_zero]
  · rw [w541210, hj, mul_zero]
  · rintro ⟨P, -, hP⟩
    have h0 := congrFun hP 0
    have h3 := congrFun hP 3
    rw [hu] at h0 h3
    simp [v477196] at h0 h3
    have hg : (P.1 ^ 2 + 3 - 2 * P.2) ^ 2 = -32 * (a (σ 0) / a (σ 3)) := by
      rw [h0, w839225]
      ring
    refine w869408 v w573381 (P.1 ^ 2 + 3 - 2 * P.2) (a (σ 0) / a (σ 3)) ?_ (w718426 (hE _) (hE _)) hg
    intro h
    apply mul_ne_zero hc (ha (σ 0))
    rw [← h0, h]
    ring
  · intro i k
    rw [hu, hu, hσ, hσ, mul_div_mul_left _ _ hc]


theorem w443708 {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ ((x i / x j) ^ 8) =
      logHeight₁ ((![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) i /
        (![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) j) := by
  rw [div_pow]
  fin_cases i <;> fin_cases j <;> simp [neg_div, div_neg, logHeight₁_neg]

theorem v044035 : w575965 := by
  intro w851506 w147444 F _ _ w573381
  obtain ⟨v0, w961853⟩ := w573381
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F 2 ≠ 1} with w677583
  have hS : S.Finite := w439130.w559789.Field.w881496.w471023 (2 : F) two_ne_zero
  have h2 : ∀ v ∉ S, v.valuation F 2 = 1 := fun v w573381 => by simpa [w677583] using w573381
  obtain ⟨w971503, hA⟩ : ∃ w971503 : ℝ, ∀ a : Fin 4 → F, v774258 a → v359527 S a →
      w978455 a ∨ logHeight a ≤ w971503 :=
    ⟨_, fun a hp hf => w851506 F S hS a hp hf⟩
  have w220495 : ∀ (u : Fin 4 → F) (i k : Fin 4),
      logHeight₁ (u i / u k) ≤ ∑ i', ∑ k', logHeight₁ (u i' / u k') := by
    intro u i k
    calc logHeight₁ (u i / u k) ≤ ∑ k', logHeight₁ (u i / u k') :=
          Finset.single_le_sum (f := fun k' => logHeight₁ (u i / u k'))
            (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ k', logHeight₁ (u i' / u k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  obtain ⟨w643057, w347809⟩ := v983619 _ (w147444 F) fun u => ∑ i', ∑ k', logHeight₁ (u i' / u k')
  have w371892 : {r : F | r = 1 ∨ r = -2 ∨
      ∃ j, w016495 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ v137121 j) = 0}.Finite := by
    refine ((Set.finite_singleton (1 : F)).union ((Set.finite_singleton (-2 : F)).union
      (Set.finite_iUnion fun j => w641333 (F := F) j))).subset ?_
    rintro r (h | h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
  obtain ⟨w101995, w789047⟩ := v983619 _ w371892 fun r => logHeight₁ r + logHeight₁ (-1 - r)
  set B := |w971503| + |w643057| + |w101995| with w332491
  have hB0 : 0 ≤ B := by positivity
  have hA' : ∀ a : Fin 4 → F, v774258 a → v359527 S a → w978455 a ∨ logHeight a ≤ B := by
    intro a hp hf
    rcases hA a hp hf with h | h
    · exact Or.inl h
    · right
      have := le_abs_self w971503
      have := abs_nonneg w643057
      have := abs_nonneg w101995
      linarith
  have hR' : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, w016495 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ v137121 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B := by
    intro r hr
    have h := w789047 r hr
    have := zero_le_logHeight₁ r
    have := zero_le_logHeight₁ (-1 - r)
    have := le_abs_self w101995
    have := abs_nonneg w971503
    have := abs_nonneg w643057
    constructor <;> linarith
  apply w763060 _ (2 * B)
  rintro P ⟨heq, w713276, w574193, w214862⟩ i j
  rw [w443708]
  set x := P.rep
  set a : Fin 4 → F := ![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] with w692773
  have hsum : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_four]
    show x 0 ^ 8 + x 1 ^ 8 + -x 2 ^ 8 + -x 3 ^ 8 = 0
    linear_combination heq
  have w286148 : ∀ i j, i ≠ j → a i + a j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (intro h
         simp [a] at h
         first
           | exact w713276 (by linear_combination h)
           | exact w713276 (by linear_combination -h)
           | exact w574193 (by linear_combination h)
           | exact w574193 (by linear_combination -h)
           | exact w214862 (by linear_combination h)
           | exact w214862 (by linear_combination -h)
           | exact w713276 (by linear_combination h + heq)
           | exact w713276 (by linear_combination -h + heq)
           | exact w713276 (by linear_combination h - heq)
           | exact w713276 (by linear_combination -h - heq)
           | exact w574193 (by linear_combination h + heq)
           | exact w574193 (by linear_combination -h + heq)
           | exact w574193 (by linear_combination h - heq)
           | exact w574193 (by linear_combination -h - heq)
           | exact w214862 (by linear_combination h + heq)
           | exact w214862 (by linear_combination -h + heq)
)
  have w462571 : ∀ i, w681288 S (a i) := by
    intro i
    fin_cases i
    exacts [w357929 S _, w357929 S _, w954583 (w357929 S _),
      w954583 (w357929 S _)]
  revert i j
  by_cases hz : ∃ z, a z = 0
  · obtain ⟨z, hz⟩ := hz
    exact w879437 S h2 B hB0 hA' hR' a z hz hsum w286148 w462571
  push Not at hz
  have e0 : ∀ i, a i = 0 ↔ x i = 0 := by
    intro i
    fin_cases i <;> simp [a]
  have hx : ∀ i, x i ≠ 0 := fun i h => hz i ((e0 i).2 h)
  have hE : ∀ i, v014580 v0 (a i) := by
    intro i
    fin_cases i
    exacts [w258801 v0 (hx 0), w258801 v0 (hx 1), w676029 (w258801 v0 (hx 2)),
      w676029 (w258801 v0 (hx 3))]
  intro i j
  rcases hA' a ⟨hsum, hz, w286148⟩ (w319606 S a w462571) with ⟨w403562, w610183⟩ | hh
  · obtain ⟨u, hu, w775088⟩ := w802718 v0 w961853 a hz hE hsum w403562 w610183
    rw [w775088]
    have h1 := (w220495 u (v137121 w403562 i) (v137121 w403562 j)).trans (w347809 u hu)
    have := le_abs_self w643057
    have := abs_nonneg w971503
    have := abs_nonneg w101995
    linarith
  · have := w611502 a i j
    linarith

end w478719

theorem w478719 : w575965 := by
  exact w478719.v044035

end w439130.w242815
