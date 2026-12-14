import P.M67108
import P.M60106

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial w873140
open w357961.w560388 (w689164)
open w357961.w080701 (w702044)

theorem w037163 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem w226875 {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

section w206673
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

theorem w513432 {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : v129527 (w702044 p) dep} (hx : 0 ≤ x)
    (w602365 : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) (hF : F ∈ w084218 dep (w702044 p) (w664217 p (w702044 p) y) (w502878 T) x) :
    ev (w702044 p) dep (w664217 p (w702044 p) y') F = 0 := by
  have h := w162881.1 (w055321 p dep y y' T T x w602365 subset_rfl hF) 0 (by simpa [v957260] using hx)
  rwa [w379477, Module.End.one_apply] at h

theorem w845027 {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : w689164 (w667447 ι V) → w689164 (w667447 ι V) → ℝ}
    (w727006 : w877795 p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ} (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (w602365 : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1 / k :=
  w727006.upper z w [] T T' a c hT sub fun _ _ h =>
    w513432 (mul_nonneg (by linarith) hN) w602365 (h w List.mem_cons_self)
end w206673

def w940986 {ι : Type} {s B : ℕ} (e : ℝ) : w996845 ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

theorem w013305 {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ w940986 e (.inr (.inl i) : w996845 ι s B) ∧ w940986 e (.inr (.inl i) : w996845 ι s B) ≤ (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

variable [v074912] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ} {len : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))) → w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))) → ℝ}

theorem w367624 (span : w171972) (hL : w885911 ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : v074912.sz k < p) (hN : 0 < N) (hy : w217070 p n y' (w491099 (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (w727006 : w877795 p (w198376 ι κ φ n s) N e (v074912.sz k) y' len) (i : Fin s) {a : ℝ} (ha : a + 5 * e ≤ w864701 k s) :
    len (.atom (.t (.inr (.inl i)) (w591434 κ i) a)) (w915440 κ n i) ≤ 1 / (v074912.sz k : ℕ) := by
  have hθ := hL.pos
  have w663229 := w035417.w057522 (s := s) hk
  have dep : ∀ l, w198376 ι κ φ n s l ≤ n := fun l => by unfold w198376; split <;> omega
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (w915440 κ n i : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))) =
      w213154 (.inr (.inr (i, fun _ => 0))) ws (w591434 κ i) (2 * w864701 k s) ∧ ∀ g, .inr (.inr (i, w904038 g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (v992182 ι n s k + 1))).toList.map fun g => .inr (.inr (i, w904038 g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold w915440 w213154
    rw [List.map_map]
    rfl
  rw [hws]
  refine w727006.upper _ _ ws _ _ a _ ⟨_, w035417.w053879 i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * w864701 k s ≤ 2 * w864701 k s - a - 2 * e := by nlinarith
  generalize 2 * w864701 k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((w285131 k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / w864701 k s ≤ w285131 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ w285131 k s * w864701 k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = w285131 k s * ((1 + 3 * e) * w864701 k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
  have w795580 : ∀ l, (w242690 (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [w242690, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [w242690]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [w242690]
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ v074912.w623496 (Fintype.card ι) n (w285131 k s)) →
      q ∈ w084218 (w198376 ι κ φ n s) (w702044 p) (w664217 p (w702044 p) fun l => eval ω (w242690 (Fintype.equivFin ι) ρ u i l))
        (w502878 (w591434 κ i)) (0 + x * N) := by
    intro ω hω
    let g₀ : ι → Fin (v992182 ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (w067630 ι n s k + 1) := w904038 g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have w399353 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have w000881 : ∀ l, eval ω (w242690 (Fintype.equivFin ι) ρ u i l) =
        w491099 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [w036628, w399353]
      exact w563781 (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    rw [zero_add]
    refine w055321 p (w198376 ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (w591434 κ i) (w591434 κ i) (x * N) (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (w242690 (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ w198376 ι κ φ n s l]
    rw [w000881]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (w285131 k s) p (lt_trans hL.w623496 hp) (w702044 p) (w534253 ι κ φ s) (w198376 ι κ φ n s)
    (w242690 (Fintype.equivFin ι) ρ u i) k (w591434 κ i) ((1 + 3 * e) * N) (x * N) 0 q dep w795580 (mul_pos hx0 hN) hM
    (w606670.2 fun a ha => (w516864.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine w513432 le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (w242690 (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ w198376 ι κ φ n s l]
  rw [w563781]
  exact ((w385640 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd (pow_dvd_pow _ (dep l))

theorem w073883 (span : w171972) (hL : w885911 ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : v074912.sz k < p) (hN : 0 < N) (hy : w217070 p n y' (w491099 (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (w938749 : (2 * s + 8) * e ≤ w864701 k s) (w396452 : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / w864701 k s) ≤ v074912.sz k)
    (w727006 : w877795 p (w198376 ι κ φ n s) N e (v074912.sz k) y' len) {x : v167553 ι φ s k}
    {dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (w350140 : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) (w328243 : w551207 x dq)
    (hR : w903476 (w834666 ι κ φ n s k x) (w940986 e) len dp (2 * e) (1 / (v074912.sz k : ℕ))) (i : Fin s) :
    len (.atom (.t (.inr (.inl i)) (w591434 κ i) (w940986 e (.inr (.inl i) : w996845 ι s (w067630 ι n s k))))) (w120647 κ n x i) < 1 := by
  have hθ := hL.pos
  have w456038 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w221876 : (0 : ℝ) < v074912.sz k := by exact_mod_cast (show 0 < v074912.sz k by have := v074912.w641148 k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (v074912.sz k : ℕ) := ⟨_, rfl⟩
  have w512593 : 0 < η := hη ▸ one_div_pos.2 w221876
  let S : Fin s → w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (w591434 κ i) (w940986 e (.inr (.inl i) : w996845 ι s (w067630 ι n s k))))
  have top : ∀ i : Fin s, w940986 e (.inr (.inl i) : w996845 ι s (w067630 ι n s k)) + 5 * e ≤ w864701 k s := fun i => by
    linarith [(w013305 (ι := ι) (B := w067630 ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (w120647 κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (w120647 κ n x i) + η := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (w727006.nonneg _ _) w512593.le
    · exact le_rfl
  have w246507 : ∀ i : Fin s, len (S i) (w493302 κ n) ≤ η := fun i => hη ▸
    w845027 w727006 hN.le ⟨_, w035417.w037229⟩ (w809611 i) (by linarith [top i])
      fun l hl => w313520 hn hy (w761740 z ρ u i l hl)
  have w962639 : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine w845027 w727006 hN.le ⟨_, w035417.w053879 j⟩ (w203052 h.le) ?_
      fun l hl => w313520 hn hy (w201932 z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have w903318 : ∀ i : Fin s, len (S i) (w915440 κ n i) ≤ η := fun i => hη ▸
    w367624 span hL hk hn hρ hu hp hN hy he w727006 i (top i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (w489150 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact w246507 i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [w489150, dif_pos hjs, Finset.sum_range_succ]
      refine (w727006.inf_le _ _ _).trans ?_
      have h₁ := w727006.triangle (S i) (S ⟨j, hjs⟩) (w120647 κ n x ⟨j, hjs⟩)
      have h₂ := w962639 i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (w120647 κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have w424931 : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i, r j + (32 * k ^ 4 + 1 + 1 / w864701 k s) * η := by
    intro i
    rw [hrj i]
    have w561511 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n) ≤ ∑ j ∈ Finset.range i, r j + 3 * η := by
      linarith [w727006.inf_le (S i) (w489150 κ n x i ⊓ w915440 κ n i) (w493302 κ n), w727006.inf_le (S i) (w489150 κ n x i) (w915440 κ n i),
        w246507 i, w903318 i, hpre i i le_rfl]
    have w966046 := w727006.nonneg (S i) (w120647 κ n x i)
    have hsum : ((w774508 κ n x i (w489150 κ n x i)).pl.map fun f =>
        dp (w774508 κ n x i (w489150 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * w136913 k s (i + 1) (x.2.2.1 i f) := by
      simp only [w774508, List.map_map, Function.comp_def, w350140]
      exact w519988 _ _
    have w693142 := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (w037163 _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((w328243.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (w350140 i f₀).symm) (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact w845027 w727006 hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (w812873 i i f₀)) 
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at w693142
    change (_ - w148637 k s (i + 1) (w528054 x i) - 2 * e) * len (S i) (w120647 κ n x i) ≤ _ at w693142
    have w150038 := w328243.2.1 i
    have w312873 := w328243.2.2 i
    have hc1 : w591178 k s 1 * w164545 k = 20 * (k : ℝ) ^ 2 * w864701 k s := by unfold w864701; field_simp
    have hc : 20 * w864701 k s ≤ w591178 k s (i + 1) * w164545 k :=
      calc 20 * w864701 k s ≤ 20 * (k : ℝ) ^ 2 * w864701 k s := mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (w228027 hk (by omega)) (w502218 k)
    have w963490 : w591178 k s (i + 1) * (k : ℝ) ^ 2 / 3 = w591178 k s (i + 1) * w164545 k / 2 * (8 * k ^ 4) := by
      unfold w164545; field_simp; ring
    rw [w963490] at w312873
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * w136913 k s (i + 1) (x.2.2.1 i f) = S₀
      at w693142 w150038 w312873
    generalize len (S i) (w120647 κ n x i) = X at w693142 w966046
    generalize ∑ j ∈ Finset.range i, r j = w943200 at w693142 w561511
    generalize w591178 k s (i + 1) * w164545 k = c at hc w150038 w312873
    have h₁ : c / 2 * X ≤ (S₀ - w148637 k s (i + 1) (w528054 x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) w966046
    have h₂ : S₀ * (w943200 + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (w943200 + 3 * η + η) :=
      mul_le_mul_of_nonneg_right w312873 (by linarith)
    have h₃ : η ≤ c / 2 * (1 / w864701 k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left w512593.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (w943200 + 3 * η + η) + 1 / w864701 k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / w864701 k s) * η := by positivity
  have w281695 := w226875 hr0 (by positivity) hB.le (fun j hj => w424931 ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / w864701 k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one w221876]
    exact w396452
  have := hrj i
  change len (S i) (w120647 κ n x i) < 1
  linarith

end w439130.w949381.w391179
