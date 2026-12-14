module
public import P.M57199
public import P.M07004

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w351061 Finset
open w938098
namespace w938098

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem w943748 {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : v686540 𝓑 P₀ y g H) : 𝓑.m + 1 ≤ g := by
  have h1 := hS.model.natDegree_eq
  have h2 : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω]
    simp
  have h3 := hS.degree.1
  omega

theorem w282643 {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : v686540 𝓑 P₀ y g H) : 0 ≤ H :=
  (w552000 _).trans (hS.table 0 0 0 0)

theorem w427803 (O : v566686 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    v080867 O (f * g) = v080867 O f * v080867 O g := by
  obtain ⟨φ, hφ, -⟩ := (w545783 F K).1 O
  have h := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

theorem w754560 (O : v566686 F K) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    v080867 O (f ^ n) = v080867 O f ^ n := by
  obtain ⟨φ, hφ, -⟩ := (w545783 F K).1 O
  have h := map_pow φ ⟨f, hf⟩ n
  rw [hφ, hφ] at h
  exact h

theorem w818594 {𝓑 : v354052 F K} {y : K} {H : ℝ} {O : v566686 F K}
    (hO : w712604 𝓑 y H O) (a : 𝓑.v185394) : ht (v080867 O (𝓑.s a)) ≤ (a.2 + 1 : ℕ) * H := by
  obtain ⟨htm, w125360⟩ := hO.2.2 𝓑.t (Or.inl rfl)
  obtain ⟨hdm, w954294⟩ := hO.2.2 (𝓑.dual a.1) (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))
  have w527694 : 𝓑.t ^ (a.2 : ℕ) ∈ O.1 := pow_mem htm _
  unfold v354052.s
  rw [w427803 O w527694 hdm, w754560 O htm]
  refine (w748277 _ _).trans ?_
  rw [w773028]
  push_cast
  nlinarith [w552000 (v080867 O 𝓑.t)]

theorem w054525 (e : ℕ) : ht (e : F) = Real.log e := by
  have h := w602686 (F := F) (e : ℤ)
  simp only [Int.cast_natCast, Nat.abs_cast] at h
  rw [h]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rw [max_eq_left (by exact_mod_cast he)]

theorem w936982 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp only [div_mul_cancel₀ _ hd.ne']
  linarith

theorem w904532 {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : v686540 𝓑 P₀ y g H) (l l' a : Fin (𝓑.m + 1)) (e : ℕ) :
    ht ((𝓑.table l l' a).eval (e : F)) ≤
      (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) := by
  set p := 𝓑.table l l' a with hp
  have w795580 : p.natDegree < 2 * g + 1 := by
    by_cases h0 : p = 0
    · rw [h0]; simp
    · have hle : p.natDegree + 𝓑.d a ≤ 𝓑.d l + 𝓑.d l' := 𝓑.w495396 l l' a h0
      have := hS.w119525 l
      have := hS.w119525 l'
      omega
  rw [eval_eq_sum_range' w795580]
  refine (w936982 _ _).trans ?_
  have w220495 : ∀ i ∈ Finset.range (2 * g + 1),
      ht (p.coeff i * (e : F) ^ i) ≤ H + i * Real.log e := by
    intro i _
    refine (w748277 _ _).trans ?_
    rw [w773028, w054525]
    have := hS.table l l' a i
    rw [← hp] at this
    linarith
  have hsum := Finset.sum_le_sum w220495
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul] at hsum
  have w759487 : (∑ i ∈ Finset.range (2 * g + 1), (i : ℝ)) = g * (2 * g + 1) := by
    have h := Finset.sum_range_id_mul_two (2 * g + 1)
    have h' : (∑ i ∈ Finset.range (2 * g + 1), i) = g * (2 * g + 1) := by
      have : (2 * g + 1 - 1) = 2 * g := by omega
      rw [this] at h
      nlinarith
    have h'' := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast at h''
    exact h''
  rw [w759487, nsmul_eq_mul] at hsum
  simp only [Finset.card_range]
  push_cast at hsum ⊢
  linarith

theorem w324565 {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {H : ℝ}
    (hS : v686540 𝓑 P₀ y 1 H) : Fintype.card 𝓑.v185394 = 0 := by
  have hm : 𝓑.m = 0 := by have := w943748 hS; omega
  rw [Fintype.card_sigma]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : l = 0 := Fin.ext (by have := l.isLt; simp; omega)
  subst hl
  simp [𝓑.d_zero]

theorem w898185 {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.v185394 → v566686 F K} (hS : v686540 𝓑 P₀ y g H) (hq : ∀ j, w712604 𝓑 y H (q j))
    (a j : 𝓑.v185394) : ht (w733991 𝓑 q a j) ≤ 2 * (g ^ 3 * H + g * Real.log (g + 1)) := by
  have hH := w282643 hS
  have hn : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  have hnr : (Fintype.card 𝓑.v185394 : ℝ) ≤ g := by exact_mod_cast hn
  unfold w733991
  refine (w429961 _ a j).trans ?_
  have w023342 : ∀ i b : 𝓑.v185394,
      ht ((Matrix.of fun j b => v080867 (q j) (𝓑.s b)) i b) ≤ g * H := by
    intro i b
    simp only [Matrix.of_apply]
    refine (w818594 (hq i) b).trans ?_
    have hb : (b.2 : ℕ) + 1 ≤ g := by
      have := b.2.isLt
      have := hS.w119525 b.1
      omega
    have hb' : (((b.2 : ℕ) + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_right hb' hH
  have hsum : ∑ i : 𝓑.v185394, ∑ b : 𝓑.v185394,
      ht ((Matrix.of fun j b => v080867 (q j) (𝓑.s b)) i b) ≤
        (Fintype.card 𝓑.v185394 : ℝ) * ((Fintype.card 𝓑.v185394 : ℝ) * (g * H)) := by
    calc _ ≤ ∑ i : 𝓑.v185394, ∑ b : 𝓑.v185394, (g : ℝ) * H :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => w023342 i b
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have w429106 : (0 : ℝ) ≤ g * H := mul_nonneg (Nat.cast_nonneg _) hH
  have h1 : (Fintype.card 𝓑.v185394 : ℝ) * ((Fintype.card 𝓑.v185394 : ℝ) * (g * H)) ≤ g ^ 3 * H := by
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝓑.v185394 := Nat.cast_nonneg _
    calc _ ≤ (g : ℝ) * ((g : ℝ) * (g * H)) := by gcongr
      _ = _ := by ring
  have w463900 : Real.log ((Fintype.card 𝓑.v185394 + 1 : ℕ) : ℝ) ≤ Real.log (g + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have w823810 : 0 ≤ Real.log ((Fintype.card 𝓑.v185394 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg (Fintype.card 𝓑.v185394) : (0 : ℝ) ≤ _)])
  have h2 : (Fintype.card 𝓑.v185394 : ℝ) * Real.log ((Fintype.card 𝓑.v185394 + 1 : ℕ) : ℝ) ≤
      g * Real.log (g + 1) := by
    gcongr
  linarith

def w484953 (g : ℕ) (H : ℝ) : ℝ :=
  (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) * H + (2 * g ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2)

theorem w479933 (O : v566686 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    v080867 O (f * g) = v080867 O f * v080867 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (w545783 F K).1 O
  have h1 := hφ ⟨f * g, mul_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f * g, mul_mem hf hg⟩ = φ ⟨f, hf⟩ * φ ⟨g, hg⟩ := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem w119609 (O : v566686 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    v080867 O (f + g) = v080867 O f + v080867 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (w545783 F K).1 O
  have h1 := hφ ⟨f + g, add_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f + g, add_mem hf hg⟩ = φ ⟨f, hf⟩ + φ ⟨g, hg⟩ := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem w457228 (O : v566686 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    v080867 O (f - g) = v080867 O f - v080867 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (w545783 F K).1 O
  have h1 := hφ ⟨f - g, sub_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f - g, sub_mem hf hg⟩ = φ ⟨f, hf⟩ - φ ⟨g, hg⟩ := map_sub φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem w084907 (O : v566686 F K) (c : F) : v080867 O (algebraMap F K c) = c :=
  ((w545783 F K).1 O).choose_spec.2.1 c

theorem w580134 (O : v566686 F K) {ι : Type} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ O.1) : v080867 O (∑ i ∈ s, x i) = ∑ i ∈ s, v080867 O (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w084907 O 0
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ O.1 := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      w119609 O (hx i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem w917682 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_prod_le s x
  simp only [ht]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hd.le

theorem w834687 {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.v185394 → v566686 F K} (hS : v686540 𝓑 P₀ y g H) (hq : ∀ j, w712604 𝓑 y H (q j))
    (hN : w342859 𝓑 q) {c : F} (hc : w678170 𝓑 q c) : ht c ≤ w484953 g H := by
  have hm := w943748 hS
  have hH := w282643 hS
  have hg1 : 1 ≤ g := by omega
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have w944736 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
  have hn : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  set L := Real.log (2 * g + 2) with hL
  have w262360 : 0 ≤ L := Real.log_nonneg (by linarith)
  have w463900 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * g + 2 → Real.log x ≤ L := by
    intro x hx0 hx
    rcases hx0.eq_or_lt with rfl | hx0
    · simpa using w262360
    · exact Real.log_le_log hx0 hx
  have w160646 : ∀ e : ℕ, e ≤ g → Real.log e ≤ L := fun e he =>
    w463900 e (Nat.cast_nonneg e) (by have : (e : ℝ) ≤ g := by exact_mod_cast he
                                      linarith)
  have w203211 : Real.log 2 ≤ L := w463900 2 (by norm_num) (by linarith)
  have w083233 : ∀ e : ℕ, e ≤ g → ht ((e : ℕ) : F) ≤ L := by
    intro e he
    have h := w602686 (F := F) (e : ℤ)
    rw [Int.cast_natCast] at h
    rw [h]
    apply w463900 _ (le_trans zero_le_one (le_max_right _ _))
    have : (e : ℝ) ≤ g := by exact_mod_cast he
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact max_le (by linarith) (by linarith)
  have w710418 : ∀ j, ht (v080867 (q j) 𝓑.t) ≤ H := fun j => ((hq j).2.2 𝓑.t (Or.inl rfl)).2
  have hdiff : ∀ (j : 𝓑.v185394) (e : ℕ), e ≤ g → ht ((e : F) - v080867 (q j) 𝓑.t) ≤ 2 * L + H := by
    intro j e he
    have h1 := w727055 ((e : F)) (v080867 (q j) 𝓑.t)
    have h3 := w083233 e he
    have h2 := w710418 j
    linarith
  have hfin : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α ≤ 2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1 →
      β ≤ 2 * g ^ 3 + g ^ 2 + 2 * g + 3 → α * H + β * L ≤ w484953 g H := by
    intro α β _ _ hα hβ
    unfold w484953
    exact add_le_add (mul_le_mul_of_nonneg_right hα hH) (mul_le_mul_of_nonneg_right hβ w262360)
  have hg2 : (0 : ℝ) ≤ g ^ 2 := by positivity
  have hg3 : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ w939040
  rcases hc with ⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, (⟨j, rfl⟩ | rfl | rfl)⟩
  · rcases hf with rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩
    · refine (w710418 j).trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.ω l) (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine (w818594 (hq j) a).trans ?_
      have ha : a.2.1 + 1 ≤ g := by
        have h1 := a.2.isLt
        have h2 := hS.w119525 a.1
        omega
      have w350021 : ((a.2.1 + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast ha
      have := hfin ((a.2.1 + 1 : ℕ) : ℝ) 0 (Nat.cast_nonneg _) le_rfl (by nlinarith) (by nlinarith)
      linarith
    · have w681963 : e ≤ g := he.trans hn
      by_cases hmem : w817329 𝓑 e a b ∈ (q j).1
      · have w686547 : 𝓑.t ∈ (q j).1 := ((hq j).2.2 _ (Or.inl rfl)).1
        have w356543 : ∀ l, 𝓑.dual l ∈ (q j).1 := fun l =>
          ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
        have w193198 : ∀ c : F, algebraMap F K c ∈ (q j).1 := (q j).2.1
        have w204069 : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem (w193198 _) w686547
        have hvu : v080867 (q j) (algebraMap F K (e : F) - 𝓑.t) = (e : F) - v080867 (q j) 𝓑.t := by
          rw [w457228 _ (w193198 _) w686547, w084907]
        have w433075 : v080867 (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
          rw [hvu, sub_ne_zero]
          exact (hN.2.1 j e he).symm
        have hu0 : algebraMap F K (e : F) - 𝓑.t ≠ 0 := by
          intro h
          apply w433075
          rw [h]
          simpa using w084907 (q j) 0
        have hnum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            w817329 𝓑 e a b * (algebraMap F K (e : F) - 𝓑.t) := by
          unfold w817329
          rw [div_mul_cancel₀ _ hu0]
        have w138244 : v080867 (q j) (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            ∑ l, v080867 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F) := by
          rw [w580134 _ _ _ (fun l _ => mul_mem (w356543 l) (w193198 _))]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [w479933 _ (w356543 l) (w193198 _), w084907]
        have w107972 : v080867 (q j) (w817329 𝓑 e a b) =
            (∑ l, v080867 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) /
              ((e : F) - v080867 (q j) 𝓑.t) := by
          rw [← hvu, eq_div_iff w433075, ← w479933 _ hmem w204069, ← hnum, w138244]
        rw [w107972]
        refine (w879351 _ _).trans ?_
        have hsum := w936982 (Finset.univ : Finset (Fin (𝓑.m + 1)))
          (fun l => v080867 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F))
        have w220495 : ∀ l : Fin (𝓑.m + 1), ht (v080867 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by
          intro l
          refine (w748277 _ _).trans ?_
          have h1 := ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2
          have h2 := w904532 hS l b a e
          have h3 := w160646 e w681963
          have h4 : Real.log (2 * g + 1) ≤ L := w463900 _ (by positivity) (by linarith)
          have h5 : g * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
            apply mul_le_mul_of_nonneg_left h3; positivity
          linarith
        have w182475 : ∑ l : Fin (𝓑.m + 1), ht (v080867 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            (𝓑.m + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) := by
          refine (Finset.sum_le_sum fun l _ => w220495 l).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact le_rfl
        have hcard : Real.log ((Finset.univ : Finset (Fin (𝓑.m + 1))).card) ≤ L := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact w463900 _ (by positivity) (by push_cast; linarith)
        have hd := hdiff j e w681963
        have hinner : 0 ≤ H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by positivity
        have hmul : ((𝓑.m : ℝ) + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) ≤
            g * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) :=
          mul_le_mul_of_nonneg_right w944736 hinner
        have := hfin (2 * g ^ 2 + 2 * g + 1) (2 * g ^ 3 + g ^ 2 + g + 3) (by positivity)
          (by positivity) (by nlinarith) (by nlinarith)
        nlinarith
      · have h0 : v080867 (q j) (w817329 𝓑 e a b) = 0 := by
          simp [v080867, hmem]
        rw [h0, w158926]
        have := hfin 0 0 le_rfl le_rfl (by nlinarith) (by nlinarith)
        linarith
  · refine (w898185 hS hq a j).trans ?_
    have h1 : Real.log (g + 1) ≤ L := w463900 _ (by positivity) (by linarith)
    have h2 : (g : ℝ) * Real.log (g + 1) ≤ g * L := mul_le_mul_of_nonneg_left h1 (by positivity)
    have := hfin (2 * g ^ 3) (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [w212495]
    refine (hdiff j e (he.trans hn)).trans ?_
    have := hfin 1 2 zero_le_one zero_le_two (by nlinarith) (by nlinarith)
    linarith
  · refine (w917682 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.v185394 : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [w212495]
    refine (w917682 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.v185394 : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith

end Values

end w938098
end w387988.w897473
