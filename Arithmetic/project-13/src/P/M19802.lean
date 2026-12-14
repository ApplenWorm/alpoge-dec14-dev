import P.M76373

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
open w357961.w560388 (w689164 w850890)
variable [v074912]

namespace w205401

section lists

theorem w987015 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem w944778 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem w519988 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [w944778, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section w630204
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → v608917 p}

theorem w451053 (h1 : w852828) (x x' : w689164 (w667447 ι V)) : 0 ≤ w957111 p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem w503620 (h1 : w852828) {x x' : w689164 (w667447 ι V)}
    (h : w938566 p dep N y x' ≤ w938566 p dep N y x) :
    w957111 p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem w801945 (h1 : w852828) (x x' x'' : w689164 (w667447 ι V)) :
    w957111 p dep N y x x'' ≤ w957111 p dep N y x x' + w957111 p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem w681851 (h1 : w852828) (x x' x'' : w689164 (w667447 ι V)) :
    w957111 p dep N y x (x' ⊓ x'') ≤ w957111 p dep N y x x' + w957111 p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem w441748 (hloc : w609834) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    w938566 p dep N y (.atom (.t v T θ)) ≤ w938566 p dep N y (.atom (.t w T' θ)) := by
  show (w084218 dep _ (y v) (w502878 T) (θ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype ≤
    (w084218 dep _ (y w) (w502878 T') (θ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem w622227 {x₀ b : w689164 (w667447 ι V)} {l : List (w689164 (w667447 ι V))} (hb : b ∈ l) :
    w938566 p dep N y (w689164.v350108 x₀ l) ≤ w938566 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change w938566 p dep N y a ⊓ w938566 p dep N y (w689164.v350108 x₀ t) ≤ w938566 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end w630204

theorem w638853 {ι V : Type} {len : w689164 (w667447 ι V) → w689164 (w667447 ι V) → ℝ} {r : v922959 ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    w987015 r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem w718215 (hn : 0 < n) (l : w534253 ι κ φ s) : w198376 ι κ φ n s l ≤ n := by
  rcases l with m | c | w825404 | w874362 | u <;> simp [w198376]; omega

theorem w812873 (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : w534253 ι κ φ s) ∈ (w591434 κ i : Finset (w534253 ι κ φ s)) := by
  simp [w591434]

theorem w203052 {i j : Fin s} (h : j ≤ i) : (w591434 κ j : Finset (w534253 ι κ φ s)) ⊆ w591434 κ i := by
  intro l hl
  rcases l with m | c | w825404 | ⟨j', m⟩ | u <;> simp [w591434] at hl ⊢
  exact hl.trans h

theorem w809611 (i : Fin s) : (w708541 κ : Finset (w534253 ι κ φ s)) ⊆ w591434 κ i := by
  intro l hl
  rcases l with m | c | w825404 | ⟨j', m⟩ | u <;> simp [w591434, w708541] at hl ⊢

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem w167421 {z : ι → v608917 p} {ρ : κ → MvPolynomial ι (v608917 p)} {pl : ℕ → ι}
    {v w : w996845 ι s (w067630 ι n s k)} {l : w534253 ι κ Unit s}
    (h : w704587 (s := s) (k := k) n z ρ pl v l = w704587 (s := s) (k := k) n z ρ pl w l) :
    w197712 (s := s) (k := k) n z ρ pl v l = w197712 (s := s) (k := k) n z ρ pl w l := by
  simp only [w197712, w300491.v254319, h]

theorem w207049 (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : w534253 ι κ Unit s) (hl : l ∈ (w591434 κ j : Finset (w534253 ι κ Unit s))) :
    w704587 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        w704587 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [w591434] at hl; simp [w704587, hl, hl.trans h])

theorem w389816 (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : w534253 ι κ Unit s) (hl : l ∈ (w708541 κ : Finset (w534253 ι κ Unit s))) :
    w704587 (s := s) (k := k) n z ρ pl (.inl ()) l =
        w704587 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [w708541] at hl <;> rfl

def w814710 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (i : Fin s) :
    w534253 ι κ Unit s → MvPolynomial (Fin d) (v608917 p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem w808191 {d : ℕ} (e : ι ≃ Fin d) (z : ι → v608917 p)
    (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (w067630 ι n s k + 1)) (l : w534253 ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : v608917 p)) (w814710 e ρ pl i l) =
      w704587 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [w814710, w704587] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem w785890 {d : ℕ} (e : ι ≃ Fin d) {z : ι → v608917 p}
    {ρ : κ → MvPolynomial ι (v608917 p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : w534253 ι κ Unit s) :
    eval (fun a => z (e.symm a)) (w814710 e ρ pl i l) =
      w704587 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [w814710, w704587] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values

section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w545522 (hloc : w609834) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    w938566 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
        (w493302 (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      w938566 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
          (w922546 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  w441748 hloc (w809611 i) (fun l hl => w167421 (w389816 z ρ pl i l hl))

theorem w666148 (hloc : w609834) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    w938566 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
        (w922546 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      w938566 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
          (w922546 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  w441748 hloc (w203052 h) (fun l hl => w167421 (w207049 z ρ pl h l hl))

theorem w524141 (w477261 : w293600 v074912.w623496) (hL : w885911 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → v608917 p} {ρ : κ → MvPolynomial ι (v608917 p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : v074912.sz k < p) {N : ℝ}
    (hN : (v074912.sz k : ℝ) ≤ N)
    (i : Fin s) :
    w938566 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
        (w915440 (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      w938566 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
          (w922546 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < v074912.sz k := by exact_mod_cast
                                           (show 0 < v074912.sz k by have := v074912.w641148 k; omega)
  have w128625 : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have w494155 : v074912.w623496 (Fintype.card ι) n (w285131 k s) < p := lt_trans hL.w623496 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((w285131 k s : ℕ) : ℝ) * (w864701 k s * N) := by
    have h0 : (k : ℝ) / w864701 k s ≤ w285131 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have w795580 : ∀ l, (w814710 e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [w814710, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [w814710, totalDegree_X]; exact hk
    · simp only [w814710]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [w814710]
  intro q hq
  change (q : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) ∈ w084218 (w198376 ι κ Unit n s) (w080701.w702044 p)
    (w197712 (s := s) (k := k) n z ρ pl (.inr (.inl i))) (w502878 (w591434 κ i)) (w864701 k s * N)
  have hQ : (q : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) ∈ w271546 p (w198376 ι κ Unit n s)
      (w080701.w702044 p) 1 N :=
    w606670.2 fun a ha => (w516864.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ v074912.w623496 (Fintype.card ι) n (w285131 k s)) →
      (q : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) ∈ w084218 (w198376 ι κ Unit n s) (w080701.w702044 p)
        (w300491.v254319 (fun l => n - w198376 ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : v608917 p)) (w814710 e ρ pl i l))
        (w502878 (w591434 κ i)) (w864701 k s * N + w864701 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (v992182 ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (w067630 ι n s k + 1) := w904038 g₀
    have hg : ∀ a, ((ω a : ℤ) : v608917 p) = ((g (e.symm a) : ℕ) : v608917 p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have w000881 : (fun l => eval (fun a => ((ω a : ℤ) : v608917 p)) (w814710 e ρ pl i l)) =
        w704587 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact w808191 e z ρ pl i g l
    rw [w000881]
    unfold w915440 at hq
    have hmem := w622227 (p := p) (dep := w198376 ι κ Unit n s) (N := N)
      (y := w197712 (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) ∈ w084218 (w198376 ι κ Unit n s) (w080701.w702044 p)
      (w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (w502878 (w591434 κ i))
          (2 * w864701 k s * N) at hmem
    rwa [show 2 * w864701 k s * N = w864701 k s * N + w864701 k s * N by ring] at hmem
  have key := w477261 (Fintype.card ι) n (w285131 k s) p w494155 (w534253 ι κ Unit s) (w198376 ι κ Unit n s)
    (w814710 e ρ pl i) k (w591434 κ i) N (w864701 k s * N) (w864701 k s * N) q (w718215 hn) w795580
    (mul_pos hθ w128625) hM hQ hgr (fun a => z (e.symm a))
  have w296073 : (fun l => eval (fun a => z (e.symm a)) (w814710 e ρ pl i l)) =
      w704587 (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (w785890 e pl i fun c => (hρ c).2)
  rw [w296073] at key
  exact key

end main

section w283887

def w026800 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * w164545 k)

def w299047 (k s : ℕ) : ℝ := 1 / ((v074912.sz k : ℝ) * (w591178 k s 1 * w164545 k))

theorem w641291 {k : ℕ} (hk : 1 ≤ k) : 0 < w164545 k := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold w164545
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos w532320 2))

theorem w796844 {k : ℕ} (hk : 1 ≤ k) : w164545 k / (k : ℝ) ^ 2 ≤ 1 := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ w578897
  rw [div_le_one (by linarith)]
  unfold w164545
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem w437994 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < w591178 k s j := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold w591178
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold w443216
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) w532320))
  · exact pow_pos (div_pos (w641291 hk) (pow_pos w532320 2)) _

theorem w228027 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : w591178 k s 1 ≤ w591178 k s j := by
  unfold w591178
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold w443216; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (w641291 hk).le (sq_nonneg _)) (w796844 hk) (by omega)

end w283887

end w205401

open w205401 in
theorem w556044 : w205401 := by
  intro h1 hloc w477261 ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN w360284 w350140 w328243 hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := w641291 hk
  have hc1 : 0 < w591178 k s 1 := w437994 hk one_ne_zero
  have w221876 : (0 : ℝ) < v074912.sz k := by exact_mod_cast
                                                (show 0 < v074912.sz k by have := v074912.w641148 k; omega)
  have hA : 0 ≤ w026800 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ w299047 k s := (one_div_pos.2 (mul_pos w221876 (mul_pos hc1 he))).le
  set Y := w197712 (s := s) (k := k) n z ρ pl
  have w455759 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact w350140 i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n ⟨j, h⟩) (w120647 κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w120647 κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact w451053 h1 _ _
    · exact le_rfl
  have w246507 : ∀ i : Fin s, w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w493302 κ n) = 0 :=
    fun i => w503620 h1 (w545522 hloc z ρ pl N i)
  have w962639 : ∀ i j : Fin s, j ≤ i → w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w922546 κ n j) = 0 :=
    fun i j h => w503620 h1 (w666148 hloc z ρ pl N h)
  have w903318 : ∀ i : Fin s, w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w915440 κ n i) = 0 :=
    fun i => w503620 h1 (w524141 w477261 hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w489150 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (w246507 i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [w489150]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (w681851 h1 _ _ _).trans ?_
      have h2' := w801945 (p := p) (dep := w198376 ι κ Unit n s) (N := N) (y := Y) h1
          (w922546 κ n i)
        (w922546 κ n ⟨j, hjs⟩) (w120647 κ n x ⟨j, hjs⟩)
      rw [w962639 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have w424931 : ∀ i : Fin s, r i ≤ w026800 k * ∑ j ∈ Finset.range i, r j + w299047 k s := by
    intro i
    rw [hrj i]
    have hD : w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (w681851 h1 _ _ _).trans ?_
      rw [w246507 i, add_zero]
      refine (w681851 h1 _ _ _).trans ?_
      rw [w903318 i, add_zero]
      exact hpre i i le_rfl
    have hD0 := w451053 (p := p) (dep := w198376 ι κ Unit n s) (N := N) (y := Y) h1 (w922546 κ n i)
      (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n)
    have w966046 := w451053 (p := p) (dep := w198376 ι κ Unit n s) (N := N) (y := Y) h1 (w922546 κ n i)
        (w120647 κ n x i)
    have hmem : w774508 κ n x i (w489150 κ n x i) ∈ (w834666 ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((w774508 κ n x i (w489150 κ n x i)).pl.map fun f =>
        dp (w774508 κ n x i (w489150 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * w136913 k s (i + 1) (x.2.2.1 i f) := by
      simp only [w774508, List.map_map, Function.comp_def, w455759]
      exact w519988 _ _
    have w693142 : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * w136913 k s (i + 1) (x.2.2.1 i f)) - w148637 k s (i + 1) (w528054 x i)) *
          w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w120647 κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * w136913 k s (i + 1) (x.2.2.1 i f)) *
          w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n) + 1 /
              (v074912.sz k : ℝ) := by
      have h := w638853 (len := w957111 p (w198376 ι κ Unit n s) N Y)
          (o := (.inl () : w996845 ι s (w067630 ι n s k)))
        (dp := dp) (e := 1 / (v074912.sz k : ℝ))
        (D := w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨w085608, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨w085608, -, rfl⟩ := List.mem_map.1 hf
          exact w503620 h1 (w441748 hloc
              (Finset.singleton_subset_iff.2 (w812873 i i w085608))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have w312873 := w328243.2.2 i
    have hc : w591178 k s 1 ≤ w591178 k s (i + 1) := w228027 hk (by omega)
    have hcpos : 0 < w591178 k s (i + 1) := w437994 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * w136913 k s (i + 1) (x.2.2.1 i f)
    set X := w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w120647 κ n x i)
    set D := w957111 p (w198376 ι κ Unit n s) N Y (w922546 κ n i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n)
    set w943200 := ∑ j ∈ Finset.range i, r j
    set c := w591178 k s (i + 1)
    have h3 : c * w164545 k * X ≤ c * (k : ℝ) ^ 2 / 3 * w943200 + 1 / (v074912.sz k : ℝ) := by
      have h4 : c * w164545 k * X ≤ (S0 - w148637 k s (i + 1) (w528054 x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [w328243.2.1 i]) w966046
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * w943200 :=
          mul_le_mul w312873 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * w164545 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * w164545 k * (w026800 k * w943200 + w299047 k s) =
        c * (k : ℝ) ^ 2 / 3 * w943200 + c / ((v074912.sz k : ℝ) * w591178 k s 1) := by
      have w681963 : w164545 k ≠ 0 := he.ne'
      have w780043 : w591178 k s 1 ≠ 0 := hc1.ne'
      have hR' : (v074912.sz k : ℝ) ≠ 0 := w221876.ne'
      unfold w026800 w299047
      field_simp
    have e2 : 1 / (v074912.sz k : ℝ) ≤ c / ((v074912.sz k : ℝ) * w591178 k s 1) := by
      rw [div_le_div_iff₀ w221876 (mul_pos w221876 hc1)]
      nlinarith
    rw [e1]
    linarith
  have w702938 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + w299047 k s ≤
      (w026800 k + 2) ^ j * w299047 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ w026800 k * ∑ j' ∈ Finset.range j, r j' + w299047 k s := w424931 ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ w026800 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := w424931 i
  have w911673 := w702938 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left w911673 (by linarith : (0 : ℝ) ≤ w026800 k + 2)
  have w294697 : w769371 k s i / (v074912.sz k : ℝ) = (w026800 k + 2) ^ ((i : ℕ) + 1) * w299047 k s := by
    unfold w769371 w026800 w299047
    rw [mul_one_div, div_div]
    ring
  rw [w294697, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end w439130.w949381.w391179.Over
