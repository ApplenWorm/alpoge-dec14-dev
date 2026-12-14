import P.M63966

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w057328 w820376.w552837
open Fintype (card)

namespace w772428

private theorem w586498 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : v992012 g P)
    (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w276559 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    w002467 c x P = aeval (Sum.elim c x) P := by
  simp [w002467, aeval_def, algebraMap_int_eq]

private theorem w164211 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (w408800.v126221.subst c P) = w002467 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = w002467 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w002467]
    · rintro (k | l) <;> simp [w002467]
  exact RingHom.congr_fun h P

private theorem w021125 {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (w408800.v126221.subst c P) = w408800.v126221.subst c (pderiv (Sum.inr l)
        P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add p q hp hq =>
    simp only [w408800.v126221.subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (w408800.v126221.subst c (X i)) =
        w408800.v126221.subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [w408800.v126221.subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [w408800.v126221.subst, pderiv_X]
        · simp [w408800.v126221.subst, pderiv_X, h]
    simp only [w408800.v126221.subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem w649520 {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ)
    (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ)
    (h : w991101 (Finset.univ.map e) (fun i => w408800.v126221.subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else w002467 c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, w573381, w975856⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply w573381
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun w975856 l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun w975856 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [w021125, w164211, mul_comm]

private theorem w142510 {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i))
        (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((w426520 ε x V A ν).A (.inl i))
      ((w426520 ε x V A ν).ν (.inl i)) (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((w426520 ε x V A ν).A (.inl i))
      ((w426520 ε x V A ν).ν (.inl i)) (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [w426520, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem w237559 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : w636955 ι s s' r' S)
    (k : v115311 ι s s' r') : w238639 (z.map f) k = f (w238639 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem w088685 {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : w636955 ι s s' r' S)
    (hf : ∀ k, f (w238639 z k) = w238639 z k) : z.map f = z := by
  cases z
  simp only [w636955.map, w636955.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section w289150
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : w289150 σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem w867840 (i : ℕ) : κ.w049674 i = 0 ∨ κ.w049674 i = 1 := by
  unfold w289150.w049674
  split_ifs <;> simp

omit [Fintype σ] in
private theorem w317872 {W : ℕ} (z : w636955 (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.v703907 z W) (i : v696134 (σ ⊕ Fin r) r' r) : (κ.v493246 z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [w289150.v493246, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem w669037 {D W l' : ℕ} (z : w636955 (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.v703907 z W) : (κ.w464261 z D W l').1 ≠ 0 ∧ (κ.w464261 z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [w289150.w464261, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem w095903 {W : ℕ} {S : Type} [CommRing S] (z : w636955 (σ ⊕ Fin r) s s' r' S)
    (hL : κ.w225876 W) (i : v696134 (σ ⊕ Fin r) r' r) :
    (κ.v493246 z i).2.2.1.natAbs + (κ.v493246 z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
      simp only [w289150.v493246, w289150.w049674] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem w545859 {D W l' : ℕ} {S : Type} [CommRing S] (z : w636955 (σ ⊕ Fin r) s s' r' S)
    (hL : κ.w225876 W) (hD : D ≤ W) :
    (κ.w464261 z D W l').2.2.1.natAbs + (κ.w464261 z D W l').2.2.2.natAbs ≤
        4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have w937357 : κ.v798554 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold w289150.v798554
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have w102958 : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.w464261 z D W l').2.2.1.natAbs ≤ l' + κ.v798554 D W := by
    simp only [w289150.w464261]
    rcases w867840 κ (s + r) with h | h <;> rcases w867840 κ s with h' | h' <;>
        simp [h, h'] <;> omega
  have h2 : (κ.w464261 z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [w289150.w464261, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end w289150

private theorem w752023 {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (v696134 (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [v696134, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem w217813 {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y)
    (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem w127987 (hF : w575420) {a : ℕ} {G G' : ℕ → ℕ}
    (hS : w820376.w057328.v155653 a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ w522146 a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨w350180, w004267⟩ := hS
  obtain ⟨-, -, w451795⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := w451795 G w350180
  have h1 : g₀ ≤ G^[1] g := h₀.trans (w350180.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (w004267 g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem w686104 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : w759676.w972680 γ
    s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : v225906 g 𝓜 I) (hg : g ≤ g') : v225906 g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, w298783, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, w586498 hdl hg,
    ⟨hW.1.trans hg, fun k => w586498 (hW.2 k) hg⟩, fun f => ⟨(w298783 f).1.trans hg, fun k =>
        w586498 ((w298783 f).2 k) hg⟩, fun β => w586498 (hP β) hg⟩

private theorem w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ}
    {t : σ → F}
    (h : w764877 e r t) (he : e ≤ e') (hr : r ≤ r') : w764877 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem w969434 (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem w597573 (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end w772428

open w772428 in
theorem w763029 : w772428 := by
  intro hC w161318 hSB w274997 w630093 w297803 hB hF a G G' w878374 hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ
      h0 hsr hr'
    hl' hD hW hsize hγ' hc' w795580 w552858 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, w924906, w604278, w957859, w535042⟩ :=
      w297803 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := w412083 a g
  obtain ⟨hg₀, w761180, w477051⟩ := w127987 hF w878374 w535042
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, w463900, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) w463900
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have w774704 : ∀ y : ℚ, 0 ≤ w351061.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have w244452 : 0 ≤ 𝓛.v319926 := by
    unfold v963597.v319926
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w774704 (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, w351061.ht (Sum.elim 𝓛.c c' k) = 𝓛.v319926 + ∑ k, w351061.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, v963597.v319926]
    ring
  have w860745 : ∑ k, w351061.ht (c' k) ≤ g * Λ :=
    calc ∑ k, w351061.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, w477261⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i))
      (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨w510055, w499421, w022477⟩ :=
    w161318 hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize w552858 (by omega) hν
  set P := w193424 𝓛 ε W D l' x V A ν span
  let w370917 : Fintype P := w510055.fintype
  have w585466 : card P ≤ w888162 (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact w499421
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      v992012 (w085921 (card σ + r) g W D l') n ∧ v992012 (w085921 (card σ + r) g W D l') d ∧
        w002467 (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          w002467 (Sum.elim 𝓛.c c') x d * f = w002467 (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, w579870, hnd⟩ := w022477 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [w276559], by
        rw [w276559, w276559]; exact hnd⟩
  choose num den hnum hden w567160 hnd using hq
  have w549597 : ∀ f : P, w002467 (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (w567160 f) f.2.1
  have w895817 := hC σ γ' r g 𝓛 c' x V A hsize w552858
  have w432594 := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c')
      (𝓛.e.trans Function.Embedding.inl)
    (w605736 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega)
        (fun i => w586498 (w895817.1 i) (by omega))
    w895817.2 w552858.ne_zero (fun f => ⟨w586498 (hnum f) hb2, w586498 (hden f) hb2, w549597 f,
        w567160 f⟩)
  rcases w432594 with hrel | ⟨w036664, Φ, w514469, w766889, 𝓜, w335936, w630163, ϑ, v, co, sym, w052936, w497603, w462405, w734129, w840679, w264725⟩
  · left
    refine w652693 hrel w761180 ?_
    rw [hsum]
    simpa only [add_zero] using w217813 (K := G g₀) (K' := G' g)
        (Y := 0) w244452 hΛ le_rfl w860745 w477051
  right
  have w577065 : w215010 (w403962.w972680.v064536 w335936) w335936 :=
      fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := w264725 ℚ w335936 _ ϑ v w577065 w462405
  have w573381 : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [w052936.1, w734129] at h
    apply mul_left_cancel₀ (w567160 f)
    rw [mul_comm, h, hnd f]
  let z := w426520 ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := w552858.ne_zero
  let w585325 : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have w776071 : ∀ k, (w585325 (w238639 z k)).elim 0 v = w238639 z k := by
    intro k
    by_cases hk : w238639 z k ∈ P
    · simp only [w585325, dite_eq_left hk, Option.elim_some]
      exact w573381 ⟨_, hk⟩
    · simp only [w585325, dite_eq_right hk, Option.elim_none]
      by_contra w713276
      exact hk ⟨Ne.symm w713276, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : w289150 σ s 𝓛.s r, κ.v703907 z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.v929462 z ∨ (∃ i, y = κ.v408170 z i) ∨ y = (κ.w464261 z D W l').1 / (κ.w464261 z D W l').2.1 ∨
        ∃ i, y = (κ.v493246 z i).1 / (κ.v493246 z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have w294529 : {κ : w289150 σ s 𝓛.s r | κ.v703907 z W}.Finite :=
    (w274997 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : w289150 σ s 𝓛.s r | κ.v703907 z W}
  let w982777 : Fintype ψ := w294529.fintype
  have hgmem : ∀ κ : ψ, (κ.1.w464261 z D W l').1 / (κ.1.w464261 z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (w669037 (D := D) (l' := l') κ.1 z hx κ.2).1
      (w669037 (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have w193654 : ∀ (κ : ψ) i, (κ.1.v493246 z i).1 ≠ 0 → (κ.1.v493246 z i).1 / (κ.1.v493246 z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (w317872 κ.1 z hx κ.2 i))
        (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : v995985 Φ (Bool × Bool) ψ (v696134 (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.w464261 z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.w464261 z D W l').2.2.2),
      fun κ i => if h : (κ.1.v493246 z i).1 = 0 then none else
        some (sym ⟨_, w193654 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.v493246 z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.v493246 z i).2.2.2)⟩
  let 𝒩 : w851305 σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map w585325, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.v493246 z i).1 = 0 → 𝒩.classes.z κ i = none :=
      fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.v493246 z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, w193654 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.v493246 z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.v493246 z i).2.2.2) := fun κ i h => dite_eq_right h
  have w599502 : 𝒩.name.map (fun o => o.elim 0 v) = w426520 ε x V A ν :=
    w088685 (fun y => (w585325 y).elim 0 v) z w776071
  have w318535 : w195455 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := w795580
      point := w552858
      normal := hN.1
      names := w599502
      named := by
        intro k φ hk
        have hk' : w585325 (w238639 z k) = some φ := (w237559 w585325 z k).symm.trans hk
        by_cases h : w238639 z k ∈ P
        · rw [show w585325 (w238639 z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show w585325 (w238639 z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, w552858.w746881, Or.inr (Or.inl rfl)⟩, w573381 _⟩
      etale := ⟨.inr ⟨_, w649520 𝓛.c 𝓛.e 𝓛.R _ w552858.etale, Or.inr (Or.inr (Or.inl rfl))⟩, w573381 _⟩
      span := ⟨.inr ⟨_, w142510 ε x w552858.ne_zero V A ν span w477261,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, w573381 _⟩
      w839306 := fun κ => κ.2.1
      w368697 := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, w573381 _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, w573381 _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.v493246 z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      w799957 := by
        intro κ
        have hg := w669037 (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.w464261 z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.w464261 z D W l').1
          rw [w573381]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.v493246 z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.v493246 z i).2.1 * v (sym ⟨_, w193654 κ i h⟩) = (κ.1.v493246 z i).1
            rw [w573381]
            exact mul_div_cancel₀ _ (w317872 κ.1 z hx κ.2 i) }
  refine ⟨w036664, Φ, ψ, w514469, w766889, w982777, 𝓜, w403962.w972680.v064536 w335936, w335936, w630163 ∘ Sum.inl, 𝒩, ϑ, v,
      w686104 w497603 w761180,
    ?_, w577065, ?_, ?_, w462405, ?_, w599502, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ w410924 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (w274997 σ s 𝓛.s r W).1).trans (w274997 σ s 𝓛.s r W).2
      have hE := w752023 (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, w604278, hg₀]
    · exact (w969434 _ _ _ _ j).trans ((w545859 κ.1 z κ.2.1 hD).trans (w957859.trans hg₀))
    · by_cases h : (κ.1.v493246 z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (w969434 _ _ _ _ j).trans ((w095903 κ.1 z κ.2.1 i).trans
          ((w597573 W D l' (card σ + r)).trans (w957859.trans hg₀)))
  ·
    intro k
    refine (w052936.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using w217813 (K := G g₀) (K' := G' g)
        (Y := 0) w244452 hΛ le_rfl w860745 w477051
  ·
    intro S _ c'' T Θ v' w101662 w575759
    obtain ⟨hT, hq', w596255⟩ := w264725 S c'' T Θ v' w101662 w575759
    have hbound : 2 * (w326601 (card σ + r) g W D l' + 1) *
        (card P * w085921 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) w924906
    exact w630093 σ γ' w036664 Φ ψ P s r r' δ g (w085921 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜
        (w403962.w972680.v064536 w335936) c' w630163 x V A ν
      v num den co sym w497603.1 w734129 w318535 (fun f =>
          ⟨hnum f, hden f, w567160 f, by rw [w573381]; exact hnd f⟩)
      S c'' T Θ v' w101662 w575759 (fun i => congrFun hT i) hq'
          (fun h hh h0 => w596255 h (w586498 hh hbound) h0)
  ·
    intro f
    refine (w840679 f).trans ?_
    rw [hsum]
    exact w217813 w244452 hΛ (Finset.sum_nonneg fun l _ => w774704 (x l)) w860745 w477051
end w403962.w820376.v477383
