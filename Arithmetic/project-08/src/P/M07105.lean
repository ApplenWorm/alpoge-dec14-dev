module

public import P.M61141

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {𝒜 : w892357} {D D' X X' w309906 R Λ : Type} [Fintype D] [Fintype D'] [Fintype X] [Fintype X']
  [Fintype w309906] [Fintype R] [Fintype Λ] {c c' nR w972062 K K' N N' : ℕ} {Ψ w306442 : ℝ} {en : D → Bool → w309906 → X}
lemma w645653.mono (h : w645653 𝒜 c nR N en K Ψ) (hc : c ≤ c') (hR : nR ≤ w972062) (hN : N ≤ N') (hK : K ≤ K') (hΨ : Ψ ≤ w306442) :
    w645653 𝒜 c' w972062 N' en K' w306442 := by
  obtain ⟨R, Λ, _, _, cl, n, w501155, V, h1, hV, h2, h3, h4, h5⟩ := h
  exact ⟨R, Λ, _, _, cl, n, w501155, V, h1.trans hR, hV, h2.mono hc hN, fun k o => (h3 k o).mono hc,
    fun k o ω => (h4 k o ω).trans hK, fun ω hω => (h5 ω hω).trans hΨ⟩

lemma w645653.up (h : w645653 𝒜 c nR N en K Ψ) (hK : K < 𝒜.z) (hc : 2 * c + 412 ≤ c') :
    w645653 (𝒜.up c') 0 nR N en K Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, w501155, V, h1, hV, h2, h3, h4, h5⟩ := h
  exact ⟨R, Λ, _, _, cl, n, w501155, V, h1, hV, (h2.mono (by omega) le_rfl).up,
    fun k o => (h3 k o).up (fun ω => (h4 k o ω).trans hK.le) hc, h4, h5⟩

lemma w645653.v382633 (h : w645653 𝒜 c nR N en K Ψ) (e : D' ≃ D) (ψ : D' → w309906 ≃ w309906) {en' : D' → Bool → w309906 → X}
    (H : ∀ k b o, en' k b o = en (e k) b (ψ k o)) : w645653 𝒜 c nR N en' K Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, w501155, V, h1, hV, h2, h3, h4, h5⟩ := h
  refine ⟨R, Λ, _, _, fun k => cl (e k), fun k o => n (e k) (ψ k o), w501155, V, h1, hV, h2.congr fun ω a =>
    w279204 ?_, fun k o => h3 _ _, fun _ _ _ => h4 .., fun ω hω => le_of_eq_of_le ?_ (h5 ω hω)⟩
  · rw [e.surjective.forall]
    exact forall_congr' fun k => by simp only [H]; symm; rw [(ψ k).surjective.forall]
  · rw [← e.sum_comp]
    exact sum_congr rfl fun k _ => (ψ k).sum_comp fun o => (n (e k) o ω : ℝ) ^ 2

lemma w645653.w855738 {e : D → Bool → Equiv.Perm X} (h : w645653 𝒜 c nR N (fun k b => e k b) K Ψ) (q : D' ≃ D) :
    w645653 𝒜 c nR N (w855738 fun k => e (q k) true * (e (q k) false)⁻¹) K Ψ :=
  h.v382633 q (fun k => (e (q k) false)⁻¹) fun k b o => by cases b <;> simp [w933934.w855738]
lemma w645653.v479103 (h : w645653 𝒜 c nR N en K Ψ) : 0 ≤ Ψ := by
  obtain ⟨R, Λ, _, _, cl, n, w501155, V, h1, hV, h2, h3, h4, h5⟩ := h
  exact le_trans (by positivity) (h5 0 (w767388.v665726 _ w501155))

lemma v596482 {n : D → w309906 → ℕ} {B : ℕ} (h : ∑ k, ∑ o, (n k o : ℝ) ^ 2 ≤ Ψ) (h' : card w309906 * card D * Ψ ≤ B ^ 2) :
    ∑ k, ∑ o, n k o ≤ B := by
  rw [← Fintype.sum_prod_type'] at h ⊢
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
  refine (abs_le_of_sq_le_sq' (sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')) B.cast_nonneg).2
  rw [card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]; gcongr
lemma w577217 {z m : ℕ} : card {j : Fin z // j < m} ≤ m := by
  simp [Fintype.card_subtype, Fin.card_filter_val_lt]

private lemma w256775 {δ : ℝ} (hδ : 0 < δ) {t r : ℕ} (ht : 1 + δ⁻¹ ≤ t) (hr : 0 < r) (u : ℕ) :
    (r : ℝ) * ((u / r + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + δ) * ((u : ℝ) ^ 2 / r) + (t * r : ℕ) := by
  have h0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h1 : ((u / r : ℕ) : ℝ) ≤ u / r := Nat.cast_div_le
  have h2 : ((u / r + 1 : ℕ) : ℝ) ^ 2 ≤ (u / r + 1) ^ 2 := by push_cast; gcongr
  have h3 : (u : ℝ) ^ 2 / r = r * (u / r) ^ 2 := by field_simp
  rw [h3, Nat.cast_mul]
  generalize (u : ℝ) / r = s at *
  have h4 : (s + 1) ^ 2 ≤ (1 + δ) * s ^ 2 + t := by
    nlinarith [mul_nonneg hδ.le (sq_nonneg (s - δ⁻¹)), mul_inv_cancel₀ hδ.ne', mul_inv_cancel_left₀ hδ.ne' s,
      mul_inv_cancel_left₀ hδ.ne' δ⁻¹]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h4) h0.le]

private lemma w253332 {𝓦 : w614186} {z : ℕ} (β : w488775 z Λ) :
    w765278 (𝓦 := 𝓦) (3 * β.1) (fun _ : Unit => id) (fun _ => β.v204373) fun x =>
      v777704 (∀ j : Fin z, j < β.1 → x β.2.1.1 (β.2.2 false j) = x β.2.1.2 (β.2.2 true j)) := by
  dsimp only [w488775.v204373]
  rcases β with ⟨m, ⟨s, t⟩, cl⟩
  refine ((w696482.v859438 (J := {j : Fin z // j < m}) (a := fun _ => s) (b := fun _ => t) (fun _ => if s = t then none
    else some ()) (fun _ => by split_ifs <;> simp [*]) _ (cl false ·) (cl true ·)).mono
    (Nat.mul_le_mul_left _ w577217) fun _ => ?_).congr fun x => by simp
  dsimp only; split_ifs
  exacts [by simp, by simpa using w577217]

theorem norm (Q B : Type) [Fintype Q] [Fintype B] (r : Q → ℕ) (hr : ∀ q, 0 < r q) (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : w892357) (X w309906 R Λ : Type) [Fintype X] [Fintype w309906] [Fintype R] [Fintype Λ]
    (w326395 : Q → Bool → w309906 → X) (ν : Q → B → w309906 → (R → F) → w488775 𝒜.z Λ) (K N w102026 : ℕ) (Ψ : ℝ)
    (w501155 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877), v162585 𝒜.P 𝒜.k 𝒜.f w501155 V →
    (∀ q v, (w326395 q v).Injective) → (∀ q b o, w300739 𝒜.Γ c (ν q b o)) →
    v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V (fun ω (a : X → Λ → 𝒜.W) => v777704 (∀ q o b (j : Fin 𝒜.z), j < (ν q b o ω).1 →
      a (w326395 q (ν q b o ω).2.1.1 o) ((ν q b o ω).2.2 false j) =
        a (w326395 q (ν q b o ω).2.1.2 o) ((ν q b o ω).2.2 true j))) →
    (∀ q b o ω, (ν q b o ω).1 ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, w767388 𝒜.σ₁ w501155 ω → ∑ q, ∑ o, ∑ b, (ν q b o ω).1 ≤ w102026) →
    (∀ ω, w767388 𝒜.σ₁ w501155 ω → ∑ q, ∑ o, (∑ b, ((ν q b o ω).v204373 : ℝ)) ^ 2 / r q ≤ Ψ) →
    w645653 𝒜 c' (card R) (N + 6 * w102026) (fun k : Σ q, Fin (r q) => w326395 k.1) (c' * (K + 1))
      ((1 + δ) * Ψ + c' * card w309906) := by
  obtain ⟨t, ht'⟩ := exists_nat_ge (1 + δ⁻¹)
  refine ⟨3 * card B + 1 + (c + card (Q × Bool) + (card B * (c + 2) + c) + card (Fin (∑ q, r q)) + 5) +
    t * ∑ q, r q, fun 𝒜 X w309906 R Λ _ _ _ _ w326395 ν K N w102026 Ψ w501155 V hV w573381 hν h hK hz hW hΨ => ?_⟩
  have hz' := w263462 (K := K) (a := 3 * card B) (Nat.lt_add_right (t * ∑ q, r q) (Nat.lt_add_right (c + card (Q × Bool) +
    (card B * (c + 2) + c) + card (Fin (∑ q, r q)) + 5) (Nat.lt_add_one _)))
  rw [mul_assoc] at hz'
  have hle : ∀ q, r q ≤ ∑ q, r q := fun q => single_le_sum (fun _ _ => zero_le) (mem_univ q)
  have ht : ∀ q o ω, (∑ b, (ν q b o ω).v204373) / r q + 1 ≤ card B * K + 1 := fun q o ω =>
    Nat.succ_le_succ ((Nat.div_le_self ..).trans (sum_le_card_nsmul _ _ _ fun b _ => by
      have := hK q b o ω; unfold w488775.v204373; split_ifs <;> omega))
  have := v568754.rw (w528174 := fun _ _ => 1) (en := fun _ : Fin (∑ q, r q) => id) (N' := 3 * w102026) w326395 w573381
    (fun q o => w300739.v361912 (ν := (ν q · o)) (hν q · o))
    (fun q n x => ∏ b, v777704 (∀ j : Fin 𝒜.z, j < (n b).1 → x (n b).2.1.1 ((n b).2.2 false j) =
      x (n b).2.1.2 ((n b).2.2 true j))) (fun q n p => if p < r q then (∑ b, (n b).v204373) / r q + 1 else 0)
    (fun q n => ∑ b, 3 * (n b).1) (fun q o ω => ⟨fun p => ?_, ?_, w765278.split (w765278.v227210
      (n := fun b _ => (ν q b o ω).v204373) fun b => w253332 _) ?_⟩)
      (fun ω hω => by simp only [← mul_sum]; have := hW ω hω; omega)
      (h.congr fun ω a => by simp [w781523])
  · refine ⟨R, _, _, _, fun k b j => .inr ((k.1, b), .inl (k.2.castLE (hle _), j)),
      fun k o ω => (∑ b, (ν k.1 b o ω).v204373) / r k.1 + 1, w501155, V, le_rfl, hV,
      (this.mono (by omega) (by simp; omega)).congr fun ω a => ?_, fun k o => ((w300739.v361912 (hν k.1 · o)).map
      fun n => (∑ b, (n b).v204373) / r k.1 + 1).mono (by omega), fun k o ω => (ht k.1 o ω).trans (by omega),
      fun ω hω => ?_⟩
    ·
      rw [one_mul]
      refine w279204 ⟨fun H q o p j hj => ?_, fun H k o j hj => H k.1 o _ j (by simpa using hj)⟩
      by_cases hp : p < r q
      exacts [H ⟨q, p, hp⟩ o j (by simpa [hp] using hj), by simp [hp] at hj]
    ·
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hΨ ω hω) (by positivity))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left ..)) (by positivity)))
      simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum,
        Nat.cast_sum, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      rw [mul_comm _ (card w309906 : ℝ), ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun o _ => ?_
      rw [← Nat.cast_sum]
      exact w256775 hδ ht' (hr q) _
  ·
    have := ht q o ω; dsimp only; split_ifs <;> omega
  ·
    rw [← mul_sum]
    have := sum_le_card_nsmul univ _ _ fun b _ => hK q b o ω
    simp at this ⊢; omega
  ·
    rw [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right (hle q)]
    exact (Nat.lt_mul_div_succ _ (hr q)).le

theorem v941934 (D L w527648 C : Type) [Fintype D] [Fintype C] (hC : 2 * card D < card C)
    [Fintype L] [AddCommGroup L] [Fintype w527648] (w501155 : L ≃ w527648)
    (c : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ c', ∀ (𝒜 : w892357) (X X' : Type) [Fintype X] [Fintype X'] [Nonempty X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X')
    (ε : X' × (C → L) ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    w645653 𝒜 c nR N (w855738 π) K Ψ → c' * (K + 1) < 𝒜.z → card X * card D * Ψ ≤ B ^ 2 → ∃ w306442 : ℝ,
    w645653 𝒜 c' nR (N + 6 * B) (fun (k : D × w527648 × w527648) b o => (w855738 π' k.1 b o, cond b k.2.2 k.2.1)) (c' * (K + 1)) w306442 ∧
      card X' * card w527648 ^ 2 * w306442 ≤
        (1 + δ) * card X * Ψ + c' * card X' ^ 2 := by
  obtain ⟨c', hn⟩ := norm (D × w527648 × w527648) (C → L) (fun _ => 1) (fun _ => one_pos)
    (c + card (C → L) + 414) hδ
  refine ⟨c' + c' * card w527648 ^ 2,
    fun 𝒜 X X' _ _ _ π π' ε v nR N K B Ψ hL
      ⟨R, Λ, _, _, cl, n, lb, V, h1, hV, h2, h3, h4, h5⟩ hz hB => ?_⟩
  obtain ⟨χ, hχ⟩ := w300727 hC π'
  have hK := Nat.mul_le_mul_right (K + 1) (c'.le_add_right (c' * card w527648 ^ 2))
  have hS := h2.v485645 (fun _ x => (((ε.symm x).1, w501155 ((ε.symm x).2 (χ (ε.symm x).1))), (ε.symm x).2))
    (fun y => ε (y.1.1, y.2)) (fun _ _ => by simp) (c' := 0) fun _ => w300739.const _
  obtain ⟨act, hact⟩ : ∃ act : D × w527648 × w527648 → (C → L) → X' → Prop, ∀ k l f o, act (k, l) f o ↔
    (w501155 (f (χ o)), w501155 ((f + v k o) (χ (π' k o)))) = l :=
    ⟨fun q f o => (w501155 (f (χ o)), w501155 ((f + v q.1 o) (χ (π' q.1 o)))) = q.2, fun _ _ _ _ => Iff.rfl⟩
  have w262360 : (0:ℝ) < card w527648 := by
    rw [← Fintype.card_congr w501155]; exact_mod_cast Fintype.card_pos
  have := hn 𝒜 _ X' R _ (fun k b o => (w855738 π' k.1 b o, cond b k.2.2 k.2.1)) (fun q f o ω =>
    (if act q f o then n q.1 (ε (o, f)) ω else 0, (false, decide (π' q.1 o ≠ o)),
      fun b j => (cond b (f + v q.1 o) f, cl q.1 b j))) K N B
      (card (C → L) / card w527648 ^ 2 * Ψ) lb V hV
      (fun q b o o' h => w576120 _ _ _ (congrArg Prod.fst h))
      (fun q f o => ((h3 q.1 (ε (o, f))).mono (by omega)).map fun s => ((if act q f o then s else 0,
        (false, decide (π' q.1 o ≠ o)), fun b j => (cond b (f + v q.1 o) f, cl q.1 b j)) : w488775 _ _))
      ((hS.mono (by omega) le_rfl).congr fun ω a => w279204 ?_)
      (fun q b o ω => by dsimp only; split_ifs; exacts [h4 .., zero_le]) (by omega)
      (fun ω hω => ?_) fun ω hω => ?_
  ·
    refine ⟨_, (this.v382633 (Equiv.sigmaUnique _ _).symm (fun _ => .refl _) fun _ _ _ => rfl).mono
      (by omega) h1 le_rfl hK le_rfl, ?_⟩
    rw [← Fintype.card_congr ε, Fintype.card_prod X']
    push_cast
    rw [mul_add]
    refine add_le_add (le_of_eq (by field_simp)) ?_
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ c')
      (sq_nonneg (card X' : ℝ))]
  ·
    simp only [ε.surjective.forall, Prod.forall, w855738, Bool.cond_true, Bool.cond_false, id, hL.1,
      Equiv.symm_apply_apply]
    refine forall_congr' fun k => ⟨fun H o f j hj => ?_, fun H l l' o f j hj => ?_⟩
    · have := H _ _ o f j (hj.trans_eq (ite_eq_left ((hact ..).2 rfl)).symm)
      by_cases ho : π' k o = o
      · simpa [ho, hL.2 k o ho] using this
      · simpa [ho] using this
    · split_ifs at hj with ha
      swap; · omega
      cases (hact ..).1 ha
      have := H o f j hj
      by_cases ho : π' k o = o
      · simpa [ho, hL.2 k o ho] using this
      · simpa [ho] using this
  ·
    refine le_of_eq_of_le ?_ (v596482 (h5 ω hω) hB)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [← ε.sum_comp, Fintype.sum_prod_type (α₁ := X'), sum_comm]
    exact sum_congr rfl fun o _ => by rw [sum_comm]; simp [hact]
  ·
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h5 ω hω) (by positivity))
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← ε.sum_comp, Fintype.sum_prod_type (α₁ := X'), sum_comm, mul_sum]
    refine sum_le_sum fun o _ => ?_
    by_cases ho : π' k o = o
    · simp [w488775.v204373, ho]; positivity
    have e : ∑ f, (n k (ε (o, f)) ω : ℝ) ^ 2 =
        ∑ l, ∑ f, if act (k, l) f o then (n k (ε (o, f)) ω : ℝ) ^ 2 else 0 := by
      rw [sum_comm]; simp [hact]
    rw [e, mul_sum]
    refine sum_le_sum fun l _ => ?_
    simp only [w488775.v204373, ho, ne_eq, not_false_eq_true, decide_true, Bool.false_eq_true, ite_false, Nat.cast_one, div_one,
      Nat.cast_ite, Nat.cast_zero]
    refine (w567389 (act (k, l) · o) fun f => n k (ε (o, f)) ω).trans
      (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
    rw [le_div_iff₀ (by positivity), ← Fintype.card_congr w501155]
    exact_mod_cast w096863 (hχ k o ho) _ fun f g hf hg => by
      simpa [and_comm] using ((hact ..).1 hf).trans ((hact ..).1 hg).symm

end
end w357961.v810778.v900361
