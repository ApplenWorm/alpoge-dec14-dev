module
public import P.M52602
public import P.M99787

@[expose] public section

noncomputable section

namespace w387988.w897473

open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset

namespace w940009

section w405624

variable {R F : Type} [Field R] [Field F] (z : v294081 R F)

private theorem w557432 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [v294081.val, h]

private theorem v939105 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem v701206 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (z.A.sub_mem ha hb), ← map_sub]
  rfl

private theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem w420408 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∏ i ∈ s, f i ∈ z.A ∧ z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨z.A.one_mem, v511997 z⟩
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hA, w573381⟩ := ih h'
    have w741467 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨z.A.mul_mem w741467 hA, by rw [v939105 z w741467 hA, w573381]⟩

private theorem w236585 {a : R} (ha : a ∈ z.A) (h0 : z.val a ≠ 0) (hinv : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, v767216])
  have h1 := v939105 z ha hinv
  rw [mul_inv_cancel₀ ha0, v511997] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end w405624

section Bounds

variable {G : ℕ → ℕ}

private theorem w253630 (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem w118098 (hG : w767388 G) (b : ℕ) : 4 ≤ G b := by
  have h : (2 : ℕ) ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (by norm_num : 4 = 2 ^ 2) ▸ h.trans (hG.2 b)

private theorem w496146 (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact w253630 hG _)

private theorem w032978 (hG : w767388 G) {y : ℕ} (hy : 4 ≤ y) : 100 * y ≤ G y := by
  have h1 : 6 ^ 3 ≤ (y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (y + 2) ^ 4 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 100 * y ≤ (y + 2) * (y + 2) ^ 3 := by nlinarith
    _ = (y + 2) ^ 4 := by ring
    _ ≤ _ := h2
    _ ≤ G y := hG.2 y

private theorem w353570 (hG : w767388 G) {b a₁ a₂ a₃ a₄ : ℕ} (h₁ : a₁ ≤ G b) (h₂ : a₂ ≤ G b)
    (h₃ : a₃ ≤ G b) (h₄ : a₄ ≤ G b) : 16 * a₁ + 16 * a₂ + a₃ + a₄ + 64 ≤ G^[2] b := by
  have h4 := w118098 hG b
  have h := w032978 hG h4
  rw [show G^[2] b = G (G b) from rfl]
  omega

end Bounds

private theorem w645148 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, he⟩

private theorem w439935 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {𝓑 : v354052 k K}
    {ι : Type} [DecidableEq ι] (w855606 : w922596) (hK : w030724 k K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) :
    Nonempty (v938478 P) := by
  obtain ⟨E, _, _, _, _, y, -, hadj, hind, w197245⟩ := w855606 k K P.L hK
  choose D w058356 w215061 using fun j => w197245 (P.pd j) 0
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact ⟨{ E := E, y := y, independent := hind, adjoin_eq := hadj, pd := D, w871231 := w058356
           w286263 := fun j f => by simp [w215061] }⟩

end w940009

open w940009 in
theorem w045881 : w940009 := by
  intro w497603 w345046 w851231 w362305 w528673 w194825 w551916 w311626 hPow w234977 w606282 w251088 w006045 w949482 w720662 w912555 w164660 w079452
    w475310 w069265 G G' w922230 w725371 w702120 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hz
  have hG := w922230.1
  obtain ⟨Γ, hcard, hrep, hΓ, hm⟩ := w362305 G hG F K 𝓑 P₀ y g H q hS hPl hN
  have hGG' : ∀ b, G b ≤ G' b := fun b => (w496146 hG (by norm_num : 1 ≤ 99) b).trans (w922230.2 b)
  have hH : 0 ≤ H := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w387988.w552000 _).trans
    hS.height_le
  have w688451 : G (G g) ≤ G' g := (w496146 hG (by norm_num : 2 ≤ 99) g).trans (w922230.2 g)
  refine ⟨Γ, hcard.trans (hGG' g), fun f hf => w645148 (hrep f hf) w688451
    (mul_le_mul_of_nonneg_right (by exact_mod_cast w688451) (by linarith)), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  have w710418 : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have w877104 : ∀ j l, 𝓑.dual l ∈ (q j).1 := fun j l => ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    show 𝓑.t ^ (b.2 : ℕ) * 𝓑.dual b.1 ∈ (q j).1 from mul_mem (pow_mem (w710418 j) _) (w877104 j _)
  have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a => (hT.deriv i _ (hΓ.2.2.1 a)).1
  obtain ⟨P'⟩ := hPow F K hS.w482450 𝓑.D (𝓑.v185394 ⊕ M)
  obtain ⟨z', hz'⟩ := w606282 F K 𝓑.D (𝓑.v185394 ⊕ M) P' (Sum.elim q x) (by
    rintro (j | i) f hf
    · exact (hPl j).1 f hf
    · exact hx i f hf)
  obtain ⟨-, w107972⟩ := w851231 F K 𝓑 q M x P z P' z' w234977 (fun j => (hPl j).1) hN hsq hsx hz hz' e D β
  obtain ⟨S', hS'⟩ := w345046 P'.L F M L S z' fun j _ => by
    have h := hz'.const ((j : F)⁻¹)
    rw [map_inv₀, map_natCast] at h
    exact h
  obtain ⟨Y⟩ := w439935 (𝓑 := 𝓑) w251088 hS.w482450 P'
  obtain ⟨𝒪⟩ := w006045 F K 𝓑 M P' Y
  obtain ⟨Φ, hΦ⟩ := w194825 F K 𝓑 M P' Y e
  obtain ⟨Φ₀, w946323⟩ := w194825 F K 𝓑 M P' Y 0
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hconst : ∀ c : F, w678170 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv i₀ _ hf).2 0 (Nat.zero_le _)
    obtain ⟨-, w573381⟩ := hz'.mem (.inr i₀) _ (hT.deriv i₀ _ hf).1
    change z'.val _ = v080867 (x i₀) _ at w573381
    rw [AlgHom.commutes, (hz'.const c).2] at w573381
    rw [Function.iterate_zero, id, ← w573381] at h
    simpa using h
  have w146819 : ∀ e' : ℕ, v597120 P' e' ∈ z'.A ∧
      z'.val (v597120 P' e') = ∏ j, ((e' : F) - v080867 (q j) 𝓑.t) := by
    intro e'
    have hmem : ∀ j ∈ (univ : Finset 𝓑.v185394), (e' : P'.L) - P'.x (.inl j) 𝓑.t ∈ z'.A ∧
        z'.val ((e' : P'.L) - P'.x (.inl j) 𝓑.t) = (e' : F) - v080867 (q j) 𝓑.t := by
      intro j _
      have hc := hz'.const (e' : F)
      rw [map_natCast] at hc
      obtain ⟨hA, w573381⟩ := hz'.mem (.inl j) 𝓑.t (w710418 j)
      exact ⟨z'.A.sub_mem hc.1 hA, by rw [v701206 z' hc.1 hA, hc.2, w573381]; rfl⟩
    obtain ⟨hA, w573381⟩ := w420408 z' univ _ fun j hj => (hmem j hj).1
    refine ⟨hA, ?_⟩
    rw [v597120, w573381]
    exact Finset.prod_congr rfl fun j hj => (hmem j hj).2
  have hnz : ∀ e' ≤ Fintype.card 𝓑.v185394, ∏ j, ((e' : F) - v080867 (q j) 𝓑.t) ≠ 0 := fun e' w681963 =>
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hN.2.1 j e' w681963).symm
  have w502249 : ∀ e₁ ≤ Fintype.card 𝓑.v185394, ∀ e₂ ≤ Fintype.card 𝓑.v185394,
      v597120 P' e₁ / v597120 P' e₂ ∈ S'.V 0 2 (16 * (𝓑.m + Fintype.card 𝓑.v185394 + 4)) := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨hA₁, hv₁⟩ := w146819 e₁
    obtain ⟨hA₂, hv₂⟩ := w146819 e₂
    have h0 : z'.val (v597120 P' e₂) ≠ 0 := by rw [hv₂]; exact hnz e₂ he₂
    have hinv := hz'.inv _ hA₂ h0
    rw [hS', div_eq_mul_inv]
    refine ⟨z'.A.mul_mem hA₁ hinv, ?_⟩
    rw [v939105 z' hA₁ hinv, w236585 z' hA₂ h0 hinv, hv₁, hv₂]
    have h := (S.mul_mem _ _ _ _ _ _ _ _ (hconst _ (Or.inr (Or.inr ⟨e₁, he₁, Or.inr (Or.inl rfl)⟩)))
      (hconst _ (Or.inr (Or.inr ⟨e₂, he₂, Or.inr (Or.inr rfl)⟩))))
    exact S.mono 0 2 2 0 _ le_rfl (Nat.zero_le _) (by simpa [one_add_one_eq_two] using h)
  have ht : 𝓑.t ∈ Γ := hΓ.1
  have hdiff : ∀ i (e' : ℕ), e' ≤ Fintype.card 𝓑.v185394 →
      (P'.x (.inr i) 𝓑.t - (e' : P'.L))⁻¹ ∈ S'.V (Pi.single i 1) 0 0 := by
    intro i e' w681963
    obtain ⟨w713276, w712974⟩ := hT.diff i (e' : F) (Or.inr (Or.inr ⟨e', w681963, rfl⟩))
    obtain ⟨hxA, hxv⟩ := hz'.mem (.inr i) 𝓑.t (hT.deriv i _ ht).1
    change z'.val _ = v080867 (x i) 𝓑.t at hxv
    have hc := hz'.const (e' : F)
    rw [map_natCast] at hc
    have w598513 := z'.A.sub_mem hxA hc.1
    have huv : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) = v080867 (x i) 𝓑.t - e' := by
      rw [v701206 z' hxA hc.1, hxv, hc.2]
    have h0 : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) ≠ 0 := by rw [huv]; exact sub_ne_zero.2 w713276
    have hinv := hz'.inv _ w598513 h0
    rw [hS']
    exact ⟨hinv, by rw [w236585 z' w598513 h0 hinv, huv]; exact w712974⟩
  set c := 16 * (𝓑.m + Fintype.card 𝓑.v185394 + 4) with hc
  have hcoeff : ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.w178487 l n i) ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j)) := by
    intro l n i j hnj
    have h := w528673 w497603 w079452 F K 𝓑 y H q Γ M x L S P' z' Y 𝒪 hPl hN hΓ hx hz' hT l n i j hnj
    rw [hS']
    exact ⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩
  have w841431 : ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.v915987 (Y.v798554 l n) a b ∈
      S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.v915987 (Y.v798554 l n) a b ∈ S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) := by
    intro l n a b hn
    have h := w551916 w497603 w079452 F K 𝓑 y H q Γ M x L S P' z' Y e Φ hPl hN hΓ hx hz' hT he hΦ l n a b hn
    have h₀ := w551916 w497603 w079452 F K 𝓑 y H q Γ M x L S P' z' Y 0 Φ₀ hPl hN hΓ hx hz' hT (Nat.zero_le _) w946323 l n a b hn
    rw [hS', hS']
    exact ⟨⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩, ⟨h₀.1, by convert h₀.2 using 2; rw [hc]; ring⟩⟩
  have w859584 : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  have w750152 : G^[2] (Fintype.card M + 𝓑.m + k) ≤ D := by
    have h₁ : Fintype.card M + 𝓑.m + k ≤ G^[2] (g + k) := by
      have := w353570 hG (b := g + k) (a₁ := 0) (a₂ := 0) (a₃ := Fintype.card M + k) (a₄ := 𝓑.m)
        (Nat.zero_le _) (Nat.zero_le _) ((by omega : Fintype.card M + k ≤ g + k).trans (w253630 hG _))
        (hm.trans (hG.1 (by omega)))
      omega
    calc G^[2] (Fintype.card M + 𝓑.m + k) ≤ G^[2] (G^[2] (g + k)) := (hG.1.iterate 2) h₁
      _ = G^[4] (g + k) := by rw [← Function.iterate_add_apply]
      _ ≤ G^[99] (g + k) := w496146 hG (by norm_num) _
      _ ≤ G' (g + k) := w922230.2 _
      _ ≤ D := hD
  have key := w311626 G hG w702120 w069265 w079452 w475310 w720662 w912555 w164660 F K 𝓑 M P' Y 𝒪 e Φ Φ₀ c k D L S' w750152 hL
    hcoeff w841431 (fun i => ⟨hdiff i e he, by simpa using hdiff i 0 (Nat.zero_le _)⟩)
    (w502249 e he 0 (Nat.zero_le _)) (w502249 0 (Nat.zero_le _) e he) β
  rw [hS'] at key
  rw [← w107972]
  refine S.mono _ _ _ _ _ le_rfl ?_ key.2
  have h₁ : c + Fintype.card M + 𝓑.m + D ≤ G^[2] (g + D) := by
    have := w353570 hG (b := g + D) (a₁ := 𝓑.m) (a₂ := Fintype.card 𝓑.v185394)
      (a₃ := Fintype.card M + D) (a₄ := 𝓑.m) (hm.trans (hG.1 (by omega)))
      ((w859584.trans (by omega : g ≤ g + D)).trans (w253630 hG _))
      ((by omega : Fintype.card M + D ≤ g + D).trans (w253630 hG _)) (hm.trans (hG.1 (by omega)))
    rw [hc]
    omega
  calc G^[3] (c + Fintype.card M + 𝓑.m + D) ≤ G^[3] (G^[2] (g + D)) := (hG.1.iterate 3) h₁
    _ = G^[5] (g + D) := by rw [← Function.iterate_add_apply]
    _ ≤ G^[99] (g + D) := w496146 hG (by norm_num) _
    _ ≤ G' (g + D) := w922230.2 _

end w387988.w897473
