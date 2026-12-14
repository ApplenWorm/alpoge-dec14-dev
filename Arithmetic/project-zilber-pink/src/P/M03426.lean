module
public import P.M63814

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.Order
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w080701.w352282

variable {p : ℕ} [Fact p.Prime]

def w438653 (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ≥0 :=
  if j = 0 then max (w883580.v036057 p (a 0) μ) (w883580.v036057 p (c 0) μ) else w883580.v036057 p (a (j - 1)) μ

def w729883 (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j j' : ℕ) (μ : ℝ) : ℝ≥0 :=
  w163857.w255656 (w438653 p a c (j + 1) μ) (w438653 p a c j μ) (w438653 p c a (j' + 1) μ) (w438653 p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem w890355 (f : ℝ → ℝ≥0) (μ : ℝ) : w883580.v036057 p f μ = if μ ∈ v383305 p then f μ else 0 := by
  simp [w883580.v036057, Set.indicator_apply]

theorem w910524 (ha : w849085 n a) (μ : ℝ) : Antitone fun m => a m μ :=
  antitone_nat_of_succ_le fun m => ha.2.2.1 m μ

theorem w502081 (ha : w849085 n a) (μ : ℝ) : Antitone fun j => w438653 p a c j μ := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases j with _ | j
  · simp [w438653, le_max_left]
  · simp only [w438653, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, w890355]
    split_ifs
    · exact ha.2.2.1 j μ
    · exact le_rfl

theorem w304327 (ha : w849085 n a) (μ : ℝ) : w438653 p a c (n + 1) μ = 0 := by
  simp [w438653, ha.2.2.2 n le_rfl, w890355]

theorem w914165 (μ : ℝ) : w438653 p a c 0 μ = w438653 p c a 0 μ := by
  simp [w438653, max_comm]

theorem w320099 (ha : w849085 n a) (hc : w849085 n c) (m : ℕ) :
    w883580.v036057 p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), w729883 p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [w729883]
  rw [w163857.w044725 (w502081 ha μ) (w502081 hc μ) (w914165 μ) (w304327 hc μ)]
  simp only [w438653, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, w890355, Pi.sub_apply]
  split_ifs <;> simp

theorem w663929 (ha : w849085 n a) (hc : w849085 n c) (m' : ℕ) :
    w883580.v036057 p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), w729883 p a c j (m' + 1) := by
  funext μ
  rw [Finset.sum_apply]
  simp only [w729883]
  rw [w163857.w904259 (w502081 ha μ) (w502081 hc μ) (w914165 μ) (w304327 ha μ)]
  simp only [w438653, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, w890355, Pi.sub_apply]
  split_ifs <;> simp

theorem w828244 (ha : w849085 n a) {i : ℕ} (h : ∀ m, ∀ μ ∈ v383305 p, a (m + i) μ ≤ c m μ) {j j' : ℕ}
    (w610183 : j' + i < j) : w729883 p a c j j' = 0 := by
  funext μ
  apply w163857.w447393
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [w438653, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, w890355]
  split_ifs with hμ
  · exact (w910524 ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)
  · exact le_rfl

theorem w873038 {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (w883580.v036057 p f) :=
  hf.indicator (by unfold v383305; exact measurableSet_Ioo)

theorem w924496 (f : ℝ → ℝ≥0) (μ : ℝ) : w883580.v036057 p f μ ≤ f μ := by
  rw [w890355]; split_ifs <;> simp

theorem w672900 (ha : w849085 n a) (hc : w849085 n c) (j : ℕ) :
    Measurable (w438653 p a c j) := by
  rcases j with _ | j
  · unfold w438653
    simp only [↓reduceIte]
    exact (w873038 (ha.1 0)).max (w873038 (hc.1 0))
  · unfold w438653
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact w873038 (ha.1 _)

theorem w405529 (ha : w849085 n a) (hc : w849085 n c) (j j' : ℕ) : w727035 p (w729883 p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((w672900 ha hc j).min (w672900 hc ha j')).sub
      ((w672900 ha hc (j + 1)).max (w672900 hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc w729883 p a c j j' μ ≤ w438653 p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ w438653 p a c 0 μ := w502081 ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [w438653, if_true]
        exact max_le_max ((w924496 _ μ).trans (hA 0 μ)) ((w924496 _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [w729883, w438653, w890355, hμ, w163857.w255656]

section w065918
variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)

theorem w822355 {j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : S.G 0 n j E = 0 := by
  have h := S.w501587 (w727035.v665726 (p := p)) 0 hj hE
  rw [_root_.smul_zero] at h
  rw [h, w903466.zero_smul']

theorem w336125 (ha : w849085 n a) (hc : w849085 n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ v383305 p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : w695525.w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (w255659 S n a) (w255659 S n c) := by
  have hγ : ∀ j j', w727035 p (w729883 p a c j j') := w405529 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), w727035 p γ → l ≤ n → ∀ E : w131897 → ZMod (p ^ n),
      Cone (S.w083519 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  refine w695525.w681938.congr (w743488 S (Finset.range (n + 1))
    (x := fun j E => w381257 (Finset.range (n + 1)) fun j' => S.G (w729883 p a c j j') n j E)
    (y := fun j E => w381257 (Finset.range (n + 1)) fun j' => S.G (w729883 p a c j j') n j' E)
    (fun j hj E hE => w517659 (S.w152097 hE).1 fun j' _ =>
      gen _ _ (hγ j j') (by simp at hj; omega) E)
    (fun j _ E hE => w517659 (S.w152097 hE).1 fun j' hj' =>
      gen _ _ (hγ j j') (by simp at hj'; omega) E)
    fun j hj => w743488 S (Finset.range (n + 1)) (x := fun j' => S.G (w729883 p a c j j') n j)
      (y := fun j' => S.G (w729883 p a c j j') n j')
      (fun j' _ E _ => gen _ _ (hγ j j') (by simp at hj; omega) E)
      (fun j' hj' E _ => gen _ _ (hγ j j') (by simp at hj'; omega) E) fun j' hj' => ?_) ?_ ?_
  · simp only [Finset.mem_range] at hj hj'
    by_cases w610183 : j ≤ j' + i
    · exact (S.sh (w729883 p a c j j') n j j' i (hγ j j') (by omega) (by omega) w610183).mul χ
    · rw [w828244 ha h (by omega)]
      intro E E' hE
      rw [w822355 S (by omega) (w695525.w089268 hE _).v206528, w822355 S (by omega) hE.v206528,
        w822355 S (by omega) hE.snd]
  · intro E hE
    have hK := (S.w152097 hE).1
    rw [w179350 hK (g := fun j => w381257 (Finset.range (n + 1)) fun j' => S.G (w729883 p a c j j') n j E) n
      fun j hj => w517659 hK fun j' _ => gen _ _ (hγ _ _) hj E]
    beta_reduce
    rw [w352282.w131576 (s := Finset.range (n + 1)) (u := fun j' => S.G (w729883 p a c 0 j') n 0 E)
      fun j' _ => S.w006941 (hγ _ _) hE, w305512]
    unfold w255659
    refine w080701.w660159 fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [w320099 ha hc m, S.w196861 (fun j' _ => hγ _ _) (by omega) hE]
  · intro E hE
    have hK := (S.w152097 hE).1
    rw [w814369 hK (Finset.range (n + 1)) (Finset.range (n + 1))
      (f := fun j j' => S.G (w729883 p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
    rw [w179350 hK (g := fun j' => w381257 (Finset.range (n + 1)) fun j => S.G (w729883 p a c j j') n j' E) n
      fun j' hj' => w517659 hK fun j _ => gen _ _ (hγ _ _) hj' E]
    beta_reduce
    rw [w352282.w131576 (s := Finset.range (n + 1)) (u := fun j => S.G (w729883 p a c j 0) n 0 E)
      fun j _ => S.w006941 (hγ _ _) hE, w305512]
    unfold w255659
    refine w080701.w660159 fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [w663929 ha hc m, S.w196861 (fun j _ => hγ _ _) (by omega) hE]

end w065918

end w883580.Cone.Order
