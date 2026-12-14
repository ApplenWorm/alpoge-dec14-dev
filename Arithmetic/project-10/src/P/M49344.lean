import P.M61888
import P.M28137

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

variable [v074912]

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
  {y : V → ι → ℤ}

theorem w427838 (h1 : v739701) (x x' : w689164 (w667447 ι V)) : 0 ≤ w726233 p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem w030684 (h1 : v739701) {x x' : w689164 (w667447 ι V)} (h : w465421 p dep N y x' ≤ w465421 p dep N y x) :
    w726233 p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem w830600 (h1 : v739701) (x x' x'' : w689164 (w667447 ι V)) :
    w726233 p dep N y x x'' ≤ w726233 p dep N y x x' + w726233 p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem w782176 (h1 : v739701) (x x' x'' : w689164 (w667447 ι V)) :
    w726233 p dep N y x (x' ⊓ x'') ≤ w726233 p dep N y x x' + w726233 p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem w260189 (h1f : w335713) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    w465421 p dep N y (.atom (.t v T θ)) ≤ w465421 p dep N y (.atom (.t w T' θ)) := by
  show (w084218 dep _ (w664217 p _ (y v)) (w502878 T) (θ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype ≤
    (w084218 dep _ (w664217 p _ (y w)) (w502878 T') (θ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)

theorem w161762 {x₀ b : w689164 (w667447 ι V)} {l : List (w689164 (w667447 ι V))} (hb : b ∈ l) :
    w465421 p dep N y (w689164.v350108 x₀ l) ≤ w465421 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change w465421 p dep N y a ⊓ w465421 p dep N y (w689164.v350108 x₀ t) ≤ w465421 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem w638853 {r : v922959 ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * w726233 p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (w726233 p dep N y r.S f.P + w726233 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, w726233 p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, w726233 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * w726233 p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (w726233 p dep N y r.S f.P + w726233 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    w987015 r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => w726233 p dep N y r.S f.P + w726233 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR

end w630204

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem w718215 (hn : 0 < n) (l : w534253 ι κ φ s) : w198376 ι κ φ n s l ≤ n := by
  rcases l with m | c | w825404 | w874362 | u <;> simp [w198376] <;> omega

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

def w242690 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    w534253 ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

def w267720 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    w534253 ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem w563781 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : w534253 ι κ φ s) :
    eval (fun a => w (e.symm a)) (w242690 e ρ u i l) = w267720 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [w242690, w267720] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem w036628 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (w067630 ι n s k + 1)) (l : w534253 ι κ φ s) :
    w491099 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = w267720 ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [w491099, w267720]; split_ifs <;> rfl)

theorem w385640 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : w534253 ι κ φ s) :
    w267720 ρ u i z l ≡ w491099 (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [w267720, w491099]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem w201932 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : w534253 ι κ φ s) (hl : l ∈ (w591434 κ j : Finset (w534253 ι κ φ s))) :
    w491099 (s := s) (k := k) n z ρ u (.inr (.inl j)) l = w491099 (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [w591434] at hl; simp [w491099, hl, hl.trans h])

theorem w761740 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : w534253 ι κ φ s) (hl : l ∈ (w708541 κ : Finset (w534253 ι κ φ s))) :
    w491099 (s := s) (k := k) n z ρ u (.inl ()) l = w491099 (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [w708541] at hl <;> rfl

theorem w313520 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ} (hy : w217070 p n y' (w491099 (s := s) (k := k) n z ρ u))
    {v w : w996845 ι s (w067630 ι n s k)} {l : w534253 ι κ φ s}
    (h : w491099 (s := s) (k := k) n z ρ u v l = w491099 (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ w198376 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (w718215 hn l))

end spec

section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w158612 (h1f : w335713) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ}
    (hy : w217070 p n y' (w491099 (s := s) (k := k) n z ρ u)) (i : Fin s) :
    w465421 p (w198376 ι κ φ n s) N y' (w493302 (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      w465421 p (w198376 ι κ φ n s) N y' (w922546 (ι := ι) (φ := φ) (k := k) κ n i) :=
  w260189 h1f (w809611 i) (fun l hl => w313520 hn hy (w761740 z ρ u i l hl))

theorem w274220 (h1f : w335713) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ}
    (hy : w217070 p n y' (w491099 (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    w465421 p (w198376 ι κ φ n s) N y' (w922546 (ι := ι) (φ := φ) (k := k) κ n j) ≤
      w465421 p (w198376 ι κ φ n s) N y' (w922546 (ι := ι) (φ := φ) (k := k) κ n i) :=
  w260189 h1f (w203052 h) (fun l hl => w313520 hn hy (w201932 z ρ u h l hl))

theorem w623057 (h1f : w335713) (h2 : w171972) (hL : w885911 ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : v074912.sz k < p) {N : ℝ} (hN : (v074912.sz k : ℝ) ≤ N)
    {y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ} (hy : w217070 p n y' (w491099 (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    w465421 p (w198376 ι κ φ n s) N y' (w915440 (ι := ι) (φ := φ) (k := k) κ n i) ≤
      w465421 p (w198376 ι κ φ n s) N y' (w922546 (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < v074912.sz k := by exact_mod_cast (show 0 < v074912.sz k by have := v074912.w641148 k; omega)
  have w128625 : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have w494155 : v074912.w623496 (Fintype.card ι) n (w285131 k s) < p := lt_trans hL.w623496 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((w285131 k s : ℕ) : ℝ) * (w864701 k s * N) := by
    have h0 : (k : ℝ) / w864701 k s ≤ w285131 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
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
  intro q hq
  change (q : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) ∈ w084218 (w198376 ι κ φ n s) (w080701.w702044 p)
    (w664217 p (w080701.w702044 p) (y' (.inr (.inl i)))) (w502878 (w591434 κ i)) (w864701 k s * N)
  have hQ : (q : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) ∈ w271546 p (w198376 ι κ φ n s) (w080701.w702044 p) 1 N :=
    w606670.2 fun a ha => (w516864.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ v074912.w623496 (Fintype.card ι) n (w285131 k s)) →
      (q : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) ∈ w084218 (w198376 ι κ φ n s) (w080701.w702044 p)
        (w664217 p (w080701.w702044 p) fun l => eval ω (w242690 (Fintype.equivFin ι) ρ u i l)) (w502878 (w591434 κ i))
        (w864701 k s * N + w864701 k s * N) := by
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
    unfold w915440 at hq
    have hmem := w161762 (p := p) (dep := w198376 ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) ∈ w084218 (w198376 ι κ φ n s) (w080701.w702044 p)
      (w664217 p (w080701.w702044 p) (y' (.inr (.inr (i, g))))) (w502878 (w591434 κ i)) (2 * w864701 k s * N) at hmem
    have h3 := h1f p (w198376 ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (w242690 (Fintype.equivFin ι) ρ u i l)) (w591434 κ i) (w591434 κ i) (2 * w864701 k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (w242690 (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ w198376 ι κ φ n s l]
        rw [w000881]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (w718215 hn l))) subset_rfl hmem
    rwa [show 2 * w864701 k s * N = w864701 k s * N + w864701 k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (w285131 k s) p w494155 (w080701.w702044 p) (w534253 ι κ φ s) (w198376 ι κ φ n s)
    (w242690 (Fintype.equivFin ι) ρ u i) k (w591434 κ i) N (w864701 k s * N) (w864701 k s * N) q (w718215 hn) w795580
    (mul_pos hθ w128625) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (w198376 ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (w242690 (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (w591434 κ i) (w591434 κ i) (w864701 k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (w242690 (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ w198376 ι κ φ n s l]
  rw [w563781]
  exact ((w385640 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (w718215 hn l))

end main

section w283887

def w604354 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * w164545 k)
def w316332 (k s : ℕ) : ℝ := 1 / ((v074912.sz k : ℝ) * (w591178 k s 1 * w164545 k))

private theorem w641291 {k : ℕ} (hk : 1 ≤ k) : 0 < w164545 k := by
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

private theorem w437994 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < w591178 k s j := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold w591178
  rw [if_neg hj]
  apply mul_pos
  · unfold w443216
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) w532320))
  · exact pow_pos (div_pos (w641291 hk) (pow_pos w532320 2)) _

theorem w228027 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : w591178 k s 1 ≤ w591178 k s j := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold w591178
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold w443216; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (w641291 hk).le (sq_nonneg _)) (w796844 hk) (by omega)

end w283887

theorem w564439 : w978397 := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN w360284 hy w350140
    w328243 hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := w641291 hk
  have hc1 : 0 < w591178 k s 1 := w437994 hk one_ne_zero
  have w221876 : (0 : ℝ) < v074912.sz k := by exact_mod_cast (show 0 < v074912.sz k by have := v074912.w641148 k; omega)
  have hA : 0 ≤ w604354 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ w316332 k s := (one_div_pos.2 (mul_pos w221876 (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n ⟨j, h⟩) (w120647 κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w120647 κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact w427838 h1 _ _
    · exact le_rfl
  have w246507 : ∀ i : Fin s, w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w493302 κ n) = 0 :=
    fun i => w030684 h1 (w158612 h1f hn hy i)
  have w962639 : ∀ i j : Fin s, j ≤ i → w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w922546 κ n j) = 0 :=
    fun i j h => w030684 h1 (w274220 h1f hn hy h)
  have w903318 : ∀ i : Fin s, w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w915440 κ n i) = 0 :=
    fun i => w030684 h1 (w623057 h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w489150 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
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
      rw [w489150, dif_pos hjs, Finset.sum_range_succ]
      refine (w782176 h1 _ _ _).trans ?_
      have h2' := w830600 (p := p) (dep := w198376 ι κ φ n s) (N := N) (y := y') h1 (w922546 κ n i)
        (w922546 κ n ⟨j, hjs⟩) (w120647 κ n x ⟨j, hjs⟩)
      rw [w962639 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have w424931 : ∀ i : Fin s, r i ≤ w604354 k * ∑ j ∈ Finset.range i, r j + w316332 k s := by
    intro i
    rw [hrj i]
    have w561511 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (w782176 h1 _ _ _).trans ?_
      rw [w246507 i, add_zero]
      refine (w782176 h1 _ _ _).trans ?_
      rw [w903318 i, add_zero]
      exact hpre i i le_rfl
    have hD0 := w427838 (p := p) (dep := w198376 ι κ φ n s) (N := N) (y := y') h1 (w922546 κ n i)
      (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n)
    have w966046 := w427838 (p := p) (dep := w198376 ι κ φ n s) (N := N) (y := y') h1 (w922546 κ n i) (w120647 κ n x i)
    have hmem : w774508 κ n x i (w489150 κ n x i) ∈ (w834666 ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((w774508 κ n x i (w489150 κ n x i)).pl.map fun f =>
        dp (w774508 κ n x i (w489150 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * w136913 k s (i + 1) (x.2.2.1 i f) := by
      simp only [w774508, List.map_map, Function.comp_def, w350140]
      exact w519988 _ _
    have w693142 : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * w136913 k s (i + 1) (x.2.2.1 i f)) - w148637 k s (i + 1) (w528054 x i)) *
          w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w120647 κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * w136913 k s (i + 1) (x.2.2.1 i f)) *
          w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n) + 1 / (v074912.sz k : ℝ) := by
      have h := w638853 (dep := w198376 ι κ φ n s) (N := N) (y := y') (o := (.inl () : w996845 ι s (w067630 ι n s k)))
        (dp := dp) (R := (v074912.sz k : ℝ))
        (D := w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨w085608, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨w085608, -, rfl⟩ := List.mem_map.1 hf
          exact w030684 h1 (w260189 h1f (Finset.singleton_subset_iff.2 (w812873 i i w085608))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have w150038 := w328243.2.1 i
    have w312873 := w328243.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * w136913 k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (w328243.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : w591178 k s 1 ≤ w591178 k s (i + 1) := w228027 hk (by omega)
    have hcpos : 0 < w591178 k s (i + 1) := w437994 hk (by omega)
    have w681963 : w164545 k ≠ 0 := he.ne'
    have w780043 : w591178 k s 1 ≠ 0 := hc1.ne'
    have hR' : (v074912.sz k : ℝ) ≠ 0 := w221876.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * w136913 k s (i + 1) (x.2.2.1 i f)
    set X := w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w120647 κ n x i)
    set D := w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w489150 κ n x i ⊓ w915440 κ n i ⊓ w493302 κ n)
    set w943200 := ∑ j ∈ Finset.range i, r j
    set c := w591178 k s (i + 1)
    have h3 : c * w164545 k * X ≤ c * (k : ℝ) ^ 2 / 3 * w943200 + 1 / (v074912.sz k : ℝ) := by
      have h4 : c * w164545 k * X ≤ (S0 - w148637 k s (i + 1) (w528054 x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) w966046
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * w943200 := mul_le_mul w312873 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * w164545 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * w164545 k * (w604354 k * w943200 + w316332 k s) = c * (k : ℝ) ^ 2 / 3 * w943200 + c / ((v074912.sz k : ℝ) * w591178 k s 1) := by
      unfold w604354 w316332
      field_simp
    have e2 : 1 / (v074912.sz k : ℝ) ≤ c / ((v074912.sz k : ℝ) * w591178 k s 1) := by
      rw [div_le_div_iff₀ w221876 (mul_pos w221876 hc1)]
      nlinarith
    rw [e1]
    linarith
  have w702938 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + w316332 k s ≤ (w604354 k + 2) ^ j * w316332 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ w604354 k * ∑ j' ∈ Finset.range j, r j' + w316332 k s := w424931 ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ w604354 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := w424931 i
  have w911673 := w702938 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left w911673 (by linarith : (0 : ℝ) ≤ w604354 k + 2)
  have w294697 : w769371 k s i / (v074912.sz k : ℝ) = (w604354 k + 2) ^ ((i : ℕ) + 1) * w316332 k s := by
    unfold w769371 w604354 w316332
    rw [mul_one_div, div_div]
    ring
  rw [w294697, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end w439130.w949381.w391179
