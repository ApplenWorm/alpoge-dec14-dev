import P.M89925

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)
open w357961.w560388.w779380 (w756867)

namespace w035417

theorem w121831 {α : Type} (a b : w689164 α) : w756867 (a ⊓ b) = w756867 a + w756867 b := rfl
theorem w498776 {α : Type} (a : α) : w756867 (w689164.atom a) = 1 := rfl
theorem w055572 {α : Type} (q : α → Prop) (a b : w689164 α) : (a ⊓ b).v783589 q ↔ a.v783589 q ∧ b.v783589 q := Iff.rfl

theorem w461949 {α : Type} (x₀ : w689164 α) : ∀ l : List (w689164 α), w756867 (w689164.v350108 x₀ l) = w756867 x₀ + (l.map w756867).sum
  | [] => by simp [w689164.v350108]
  | a :: l => by
    have ih := w461949 x₀ l
    simp only [w689164.v350108] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, w756867, ih]
    omega

theorem w103885 {α : Type} {q : α → Prop} (x₀ : w689164 α) (h₀ : x₀.v783589 q) :
    ∀ l : List (w689164 α), (∀ w ∈ l, w.v783589 q) → (w689164.v350108 x₀ l).v783589 q
  | [], _ => by simpa [w689164.v350108] using h₀
  | a :: l, h => by
    have ih := w103885 x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [w689164.v350108] at ih ⊢
    simp only [List.foldr_cons, w689164.v783589]
    exact ⟨h a (by simp), ih⟩

theorem w006534 {ι V : Type} (o : V) (r : v922959 ι V) (c : ℕ) (h : ∀ f ∈ r.pl, w756867 f.P ≤ c) :
    w756867 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (w793557 ι V), (∀ f ∈ L, w756867 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ w689164.atom (w667447.t o {f.ϖ} (f.g + r.θ))).map w756867).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, w121831, w498776]
      nlinarith
  unfold v922959.K
  rw [w461949, w498776]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem w659443 {ι V : Type} (o : V) (r : v922959 ι V) (q : w667447 ι V → Prop) (hc : q (w667447.c r.ω r.γ))
    (w618899 : ∀ f ∈ r.pl, f.P.v783589 q ∧ q (w667447.t o {f.ϖ} (f.g + r.θ))) : (r.K o).v783589 q := by
  unfold v922959.K
  refine w103885 (q := q) (w689164.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (w055572 q _ _).2 ⟨(w618899 f hf).1, (w618899 f hf).2⟩

section w283887
variable {k s : ℕ}

private theorem w641291 (hk : 1 ≤ k) : 0 < w164545 k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold w164545; positivity

theorem w474529 (hk : 1 ≤ k) : w164545 k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold w164545
  rw [div_le_one (by positivity)]
  nlinarith

private theorem w273044 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ w591178 k s j := by
  have he := w641291 hk
  unfold w591178 w443216
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem w899378 (hk : 1 ≤ k) (j : ℕ) : w591178 k s j ≤ 1 := by
  have he0 := w641291 hk
  have he1 := w474529 hk
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold w591178 w443216
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ w164545 k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : w164545 k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (w164545 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem w290012 (hk : 1 ≤ k) : 0 ≤ w864701 k s := by
  unfold w864701
  exact div_nonneg (mul_nonneg (w273044 hk 1) (w641291 hk).le) (by positivity)

theorem w057522 (hk : 1 ≤ k) : w864701 k s ≤ 1 := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold w864701
  rw [div_le_one (by positivity)]
  have := mul_le_mul (w899378 (s := s) hk 1) (w474529 hk) (w641291 hk).le zero_le_one
  nlinarith

theorem w389061 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ w762717 k s j :=
  mul_nonneg (by positivity) (w290012 hk)

theorem w474221 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : w762717 k s j ≤ 1 + 2 * k := by
  unfold w762717
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := w290012 (s := s) hk
  have h3 := w057522 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - w864701 k s)]

theorem w424463 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : w136913 k s j G ≤ k := by
  unfold w136913 w153652
  have hc := w899378 (s := s) hk j
  have hc' := w273044 (s := s) hk (j - 1)
  have hθ := w290012 (s := s) hk
  have w736210 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have w654377 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg w736210 (by linarith : (0 : ℝ) ≤ 2 * w591178 k s (j - 1) + 4 * w864701 k s),
    mul_le_mul_of_nonneg_left hc w736210]

theorem w475203 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ w148637 k s j γ' := by
  unfold w148637
  have := mul_nonneg (w273044 (s := s) hk j) hγ
  have := w389061 (s := s) hk j
  have := w290012 (s := s) hk
  linarith

theorem w225389 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    w148637 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold w148637
  have := mul_le_mul (w899378 (s := s) hk j) hγ' hγ zero_le_one
  have := w474221 hk hs j
  have := w057522 (s := s) hk
  linarith

theorem w907424 (w206190 : w832637) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ w468242 k := by
  have := (w206190 k s hk hs).2.2.2.2.2.1
  nlinarith

theorem w759478 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end w283887


section w223371
variable {ι V : Type}
theorem w661850 (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (w667447.t z T θ : w667447 ι V).v364617 R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem w156946 (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (w667447.c ω γ : w667447 ι V).v364617 R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem w314791 (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (w667447.t z T θ : w667447 ι V).w231743 A ↔ z ∈ A := Iff.rfl
theorem w639190 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (w667447.c ω γ : w667447 ι V).w231743 A := trivial
end w223371

section w834666
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def w182892 (ι : Type) (s B : ℕ) : Set (w996845 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def w161820 (ι κ φ : Type) (s B k : ℕ) (a : w667447 (w534253 ι κ φ s) (w996845 ι s B)) : Prop :=
  a.v364617 (w468242 k) ∧ a.w231743 (w182892 ι s B)

theorem w913218 (B : ℕ) : (Sum.inl () : w996845 ι s B) ∈ w182892 ι s B := by simp [w182892]
theorem w012886 (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : w996845 ι s B) ∈ w182892 ι s B := by simp [w182892]

theorem w053879 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : w534253 ι κ φ s) ∈ w591434 κ i := by
  simp [w591434]
theorem w037229 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : w534253 ι κ φ s) ∈ w708541 κ := by
  simp [w708541]

theorem w135816 (hR : 3 ≤ w468242 k) (x : v167553 ι φ s k) (l : ι) :
    2 / (w468242 k : ℝ) ≤ (w754010 x l : ℝ) ∧ (w754010 x l : ℝ) ≤ 1 - 1 / (w468242 k : ℝ) := by
  have w573381 : (x.1 l : ℕ) < w468242 k := (x.1 l).isLt
  have w304552 : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ w468242 k := by
    have : max 2 (x.1 l : ℕ) ≤ w468242 k - 1 := max_le (by omega) (by omega)
    omega
  have e : (w754010 x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (w468242 k : ℝ) := by
    rw [w754010, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have w221876 : (0 : ℝ) < w468242 k := by exact_mod_cast (show 0 < w468242 k by omega)
  have w946990 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast w304552
  have w670618 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ w468242 k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right w946990 w221876.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one w221876]
  exact w670618

theorem w143468 (x : v167553 ι φ s k) (l : w534253 ι κ φ s) : (∃ l', w029735 x l = w754010 x l') ∨ w029735 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem w307688 (hR : 3 ≤ w468242 k) (x : v167553 ι φ s k) (l : w534253 ι κ φ s) :
    2 / (w468242 k : ℝ) ≤ (w029735 x l : ℝ) ∧ (w029735 x l : ℝ) ≤ 1 := by
  have w221876 : (0 : ℝ) < w468242 k := by exact_mod_cast (show 0 < w468242 k by omega)
  have w870891 : (3 : ℝ) ≤ w468242 k := by exact_mod_cast hR
  rcases w143468 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := w135816 hR x l'
    have hp : 0 ≤ 1 / (w468242 k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one w221876]; linarith, le_rfl⟩

private theorem w383554 (hR : 3 ≤ w468242 k) (x : v167553 ι φ s k) (l : w534253 ι κ φ s) : w029735 x l ≤ 1 := by
  have := (w307688 hR x l).2
  exact_mod_cast this

theorem w500726 (hk : 1 ≤ k) (x : v167553 ι φ s k) (i : Fin s) : 0 ≤ w528054 x i ∧ w528054 x i ≤ (k : ℝ) ^ 2 := by
  have w221876 : (0 : ℝ) < w468242 k := by exact_mod_cast (show 0 < w468242 k from Nat.one_le_two_pow)
  have w573381 : (x.2.1 i : ℕ) ≤ k * k * w468242 k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have w012822 : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * w468242 k := by
    rw [sq]; exact_mod_cast w573381
  unfold w528054
  exact ⟨by positivity, by rw [div_le_iff₀ w221876]; exact w012822⟩


theorem w303657 (i : Fin s) :
    w756867 (w915440 κ n i : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))) = 1 + (w067630 ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))),
      (∀ b, w756867 (f b) = 1) → ((L.map f).map w756867).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold w915440
  rw [w461949, w498776, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem w518373 (x : v167553 ι φ s k) (i : Fin s) (P : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))))
    {f : w793557 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))} (hf : f ∈ (w774508 κ n x i P).pl) :
    f.P = P ⊓ w915440 κ n i ⊓ w493302 κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = w136913 k s j (x.2.2.1 i f') := by
  simp only [w774508, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem w640795 (hφ : Fintype.card φ ≤ k) (x : v167553 ι φ s k) (i : Fin s)
    (P : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))) : (w774508 κ n x i P).pl.length ≤ k := by
  simp only [w774508, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem w617930 (hφ : Fintype.card φ ≤ k) (x : v167553 ι φ s k) (i : Fin s)
    (P : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))) :
    w756867 ((w774508 κ n x i P).K (.inl ())) ≤ 1 + k * (w756867 P + (1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := w006534 (Sum.inl ()) (w774508 κ n x i P) (w756867 P + (1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(w518373 x i P hf).1, w121831, w121831, w303657]; exact le_rfl)
  have hl := w640795 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem w507095 (x : v167553 ι φ s k) (j : ℕ) : w489150 κ n x (j + 1) =
    if h : j < s then w489150 κ n x j ⊓ w120647 κ n x ⟨j, h⟩ else w489150 κ n x j := rfl

theorem w858443 (hφ : Fintype.card φ ≤ k) (x : v167553 ι φ s k) : ∀ j : ℕ,
    w756867 (w489150 κ n x j) + (1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := w858443 hφ x j
    rw [w507095]
    split_ifs with h
    · rw [w121831]
      have hK : w756867 (w120647 κ n x ⟨j, h⟩) ≤
          1 + k * (w756867 (w489150 κ n x j) + (1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 2) :=
        w617930 hφ x ⟨j, h⟩ (w489150 κ n x j)
      calc w756867 (w489150 κ n x j) + w756867 (w120647 κ n x ⟨j, h⟩) + (1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (w756867 (w489150 κ n x j) + (1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 3) := w759478 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem w346633 (x : v167553 ι φ s k) : ∀ j : ℕ, w756867 (w489150 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then w756867 (w120647 κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, w507095]
    split_ifs with h
    · rw [w121831, w346633 x j]; omega
    · rw [w346633 x j]; omega

theorem v022012 (w206190 : w832637) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : v167553 ι φ s k) : ((List.finRange s).map fun i => w756867 (w120647 κ n x i)).sum ≤ w468242 k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, w756867 (w120647 κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then w756867 (w120647 κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then w756867 (w120647 κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := w346633 (κ := κ) (n := n) x s
  have h3 := w858443 (κ := κ) (n := n) hφ x s
  have hB := ((w206190 k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (w067630 ι n s k + 1) ^ Fintype.card ι ≤ (w889255 (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold w067630; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have w911673 : (k + 2) ^ s * ((1 + (w067630 ι n s k + 1) ^ Fintype.card ι) + 4) ≤
      (k + 2) ^ (2 * k + 2) * ((w889255 (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega

section w113447
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ w468242 k) (w870891 : 3 ≤ w468242 k)
include hk hR

theorem w551142 : (w493302 κ n : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))).v783589 (w161820 ι κ φ s (w067630 ι n s k) k) :=
  ⟨(w661850 _ _ _ _).2 ⟨⟨_, w037229⟩, w290012 hk, by nlinarith [w057522 (s := s) hk]⟩, w913218 _⟩

theorem w215459 (i : Fin s) :
    (w915440 κ n i : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))).v783589 (w161820 ι κ φ s (w067630 ι n s k) k) := by
  have h0 := w290012 (s := s) hk
  have h1 := w057522 (s := s) hk
  unfold w915440
  refine w103885 (q := w161820 ι κ φ s (w067630 ι n s k) k) _ ?_ _ ?_
  · exact ⟨(w661850 _ _ _ _).2 ⟨⟨_, w053879 i⟩, by linarith, by nlinarith⟩, w012886 _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(w661850 _ _ _ _).2 ⟨⟨_, w053879 i⟩, by linarith, by nlinarith⟩, w012886 _ i _⟩

include hs w870891 in
theorem w472836 (x : v167553 ι φ s k) (i : Fin s) (P : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))))
    (hP : P.v783589 (w161820 ι κ φ s (w067630 ι n s k) k)) :
    ((w774508 κ n x i P).K (.inl ())).v783589 (w161820 ι κ φ s (w067630 ι n s k) k) := by
  have h0 := w290012 (s := s) hk
  have h1 := w057522 (s := s) hk
  have hg := w500726 hk x i
  apply w659443
  · refine ⟨(w156946 _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, w639190 _ _ _⟩
    · show w980071 κ x i l ≤ 1
      unfold w980071
      split_ifs
      exacts [w383554 w870891 x l, zero_le_one]
    · show 1 / 2 ≤ w980071 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold w980071
      rw [if_pos (w053879 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact w475203 hk _ hg.1
    · exact (w225389 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := w518373 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, w215459 hk hR i⟩, w551142 hk hR⟩
    · have hG := w424463 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(w661850 _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, w913218 _⟩
      · show 0 ≤ f.g + w864701 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + w864701 k s ≤ _
        rw [hgf]
        nlinarith

include hs w870891 in
theorem w141975 (x : v167553 ι φ s k) : ∀ j : ℕ, (w489150 κ n x j).v783589 (w161820 ι κ φ s (w067630 ι n s k) k)
  | 0 => w551142 hk hR
  | j + 1 => by
    rw [w507095]
    split_ifs with h
    · exact (w055572 _ _ _).2 ⟨w141975 x j, w472836 hk hs hR w870891 x ⟨j, h⟩ _ (w141975 x j)⟩
    · exact w141975 x j
end w113447

end w834666

end w035417

theorem w041588 (w206190 : w832637) : w787071 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (w206190 k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ w468242 k := by nlinarith
  have w870891 : 3 ≤ w468242 k := by nlinarith
  have w599816 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ w468242 k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ w468242 k by omega), (show 0 < w468242 k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (w534253 ι κ φ s) ≤ w468242 k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < w198376 ι κ φ n s l ∧ w198376 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((w468242 k : ℕ) : ℝ) ≤ (w029735 x l : ℝ) ∧ (w029735 x l : ℝ) ≤ 2 - 1 / ((w468242 k : ℕ) : ℝ)
    have h := w035417.w307688 w870891 x l
    have w221876 : (1 : ℝ) ≤ w468242 k := by exact_mod_cast (show 1 ≤ w468242 k by omega)
    have : 1 / ((w468242 k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact w221876
    exact ⟨h.1, by linarith [h.2]⟩
  · exact w035417.w913218 _
  · show (((List.finRange s).map fun i => w774508 κ n x i (w489150 κ n x i)).map
      fun r => w756867 (r.K (Sum.inl ()))).sum ≤ w468242 k
    rw [List.map_map]
    exact w035417.v022012 w206190 hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, w035417.w472836 hk hs w599816 w870891 x i _ (w035417.w141975 hk hs w599816 w870891 x i), ?_⟩
    · show w667447.v364617 (w468242 k) (w667447.t (Sum.inr (Sum.inl i) : w996845 ι s (w067630 ι n s k)) (w591434 κ i) (w864701 k s))
      exact (w035417.w661850 _ _ _ _).2 ⟨⟨_, w035417.w053879 i⟩, w035417.w290012 hk,
        by nlinarith [w035417.w057522 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := w035417.w518373 x i _ hf
      refine ⟨?_, ?_⟩
      · show w198376 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end w439130.w949381
