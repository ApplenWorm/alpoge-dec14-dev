module
public import P.M48614

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217
open w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open Fintype (card)

private theorem w453411 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w819350 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (w453411 hG) m _

private theorem w914967 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w877084 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [w914967 hG (G^[i] b)]

private theorem w475500 {G : ℕ → ℕ} (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [w914967 hG (G^[i] b), Nat.mul_le_mul hx hy]

private theorem w114545 {G : ℕ → ℕ} (hG : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [w627752] using Real.log_nonneg h

private theorem w779849 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w168457 x :=
  Real.log_nonneg (le_max_left _ _)

private theorem w166390 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    w271546 p (fun _ : ν => n) K 1 (k : ℝ) ≤ w271546 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  w606670.2 fun b hb => (w606670.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem w304678 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : w300491 p κ (v129527 K fun _ : ι => n)) (h : k ≤ k') :
    w783971 p K n k r ≤ w783971 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w166390 h))

private theorem w942385 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : w363468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    w363468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, w152520, w606593, hH⟩ := h
  refine ⟨𝒳, h1.trans (w166390 hk), h2, fun Q hQ => ?_, H, w152520, w606593,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (w304678 _ hk) _) (w166390 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, w166390 hk hB,
    SetLike.le_def.1 (mul_le_mul' (w304678 _ hk) (w166390 hk)) hB'⟩

private theorem w661677 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : w980936 den num k ρ J c z τ M) (hk : k ≤ k') (w513829 : 0 ≤ J) :
    w980936 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  w330723 := h.w330723
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) w513829)⟩

theorem w930052 : w093826 := by
  intro G G' hGG' w378697 bound w652370 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum
    hr
  classical
  have hG := hGG'.1
  obtain ⟨t, ht, w225853⟩ := w378697 n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', w348608, hk'⟩ := w225853 k κ a
  set g₁ : ℕ := g + a + a + (E + k') with hg₁
  have w618864 : g ≤ g₁ := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g₁ := by
    have : max k k' ≤ k + k' := max_le (by omega) (by omega)
    omega
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hr) (Nat.cast_nonneg g)
  have hr₁ : 1 ≤ (g₁ : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w618864) hr0.le)
  obtain ⟨ρ, hρ, w137697⟩ := w652370 γ α β σ den num e u n (max k k') d a a κ E g₁ r hn hsize
    (w586498 hden w618864) (fun l => w586498 (hnum l) w618864) hr₁
  have w401770 : 0 < ρ := pos_of_mul_pos_right (one_pos.trans_le hρ) (Nat.cast_nonneg _)
  have hbound : G g₁ ≤ G' g := by
    have hgi : ∀ i, g ≤ G^[i] g := fun i => w819350 hG (Nat.zero_le i) g
    have up : ∀ {x} i, x ≤ g → x ≤ G^[i] g := fun i hx => hx.trans (hgi i)
    have lift : ∀ {x i} j, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun _ hx hij =>
      hx.trans (w819350 hG hij g)
    have w342257 : t ≤ G^[2] g :=
      ht.trans (w114545 hG (w877084 hG (up 0 (by omega)) (hgi 0)))
    have w601993 : a ≤ G^[6] g :=
      w475500 hG (up 5 (by omega)) (w877084 hG (w475500 hG
        (w475500 hG (up 2 (by omega)) (up 2 (by omega))) (lift 3 w342257 (by norm_num)))
        (up 4 (by omega)))
    have hs : n + g + k + κ + a ≤ G^[7] g :=
      (show n + g + k + κ + a ≤ (g + g) + a by omega).trans
        (w877084 hG (lift 6 (w877084 hG (hgi 0) (hgi 0)) (by norm_num)) w601993)
    have w650350 : g₁ ≤ G^[9] g :=
      w877084 hG (w877084 hG (lift 7 (w877084 hG (hgi 6) w601993) le_rfl)
        (lift 7 w601993 (by norm_num))) (w348608.trans (w114545 hG hs))
    exact (w114545 hG w650350).trans ((w819350 hG (by norm_num) g).trans
      (hGG'.2 g))
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) w401770.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm w887369 => ?_⟩
  have w513829 : 0 < J :=
    pos_of_mul_pos_right ((one_pos.trans_le (w421693 F)).trans_le hP.discr) w401770.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l =>
    ⟨(mul_nonneg_iff_of_pos_right w513829).1 ((w779849 _).trans (hP.size l).1), (hP.size l).2⟩
  refine w137697 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (w661677 hP (le_max_left _ _) w513829.le) (by positivity) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      have w532320 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp w729626 s w594804
    exact w942385 (hk' p (w080701.w702044 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) ((bound γ α den g hden).1 _ _)
      (fun l => (bound γ α (num l) g (hnum l)).1 _ _) w594804 hτ
      (w887369 p (lt_of_le_of_lt (le_max_left _ _) hp) w729626 s)) (le_max_right _ _)

end w439130.V.w618655.v477383
