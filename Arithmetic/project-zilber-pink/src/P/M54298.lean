module
public import P.M78630
public import P.M68143

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

variable {X : w213904} {R : w913560} {δ : ℝ} {a b c : ℕ → ℕ}

section w820043
variable {τ : Fin 7 → ℝ≥0} (W : w380013 X R τ) (s : w816080)
private theorem w380013.w053457 (x : w667447 (w300491 v998482)) : W.ev s (.atom x) = (s.S R.n x).eval W.val := by
  simp [w380013.ev, w689164.w927662]
private theorem w380013.w135858 (x y : w689164 (w667447 (w300491 v998482))) : W.ev s (x ⊔ y) = W.ev s x ⊔ W.ev s y := by
  simp [w380013.ev, w689164.w730700, w689164.w325544]

private theorem w380013.w051246 (x : w689164 (w667447 (w300491 ℤ))) :
    W.ev s (up _ x) = x.eval fun a => W.ev s (.atom (a.map fun z l => (z l : v998482))) := by
  simp [w380013.ev, up, w689164.w979088, w689164.v803917, w689164.w927662]; rfl
private theorem w380013.w602809 (x y : w689164 (w667447 (w300491 ℤ))) :
    W.ev s (up _ (x ⊓ y)) = W.ev s (up _ x) ⊓ W.ev s (up _ y) := by
  simp only [w380013.w051246, w689164.w148012]
private theorem w380013.w336725 (x y : w689164 (w667447 (w300491 ℤ))) :
    W.ev s (up _ (x ⊔ y)) = W.ev s (up _ x) ⊔ W.ev s (up _ y) := by
  simp only [w380013.w051246, w689164.w325544]
private theorem w543277 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : up v998482 (.atom (.c ω γ)) = .atom (.c ω γ) := rfl
private theorem w983241 (γ : ℝ) : up v998482 (w016332.o γ) = .atom (.t 0 {6} γ) := by
  show w689164.atom (w667447.t (fun l => ((0 : w300491 ℤ) l : v998482)) {6} γ) = _
  congr

private theorem w380013.w641268 (x₀ : w689164 (w667447 (w300491 ℤ))) (l : List (w689164 (w667447 (w300491 ℤ)))) :
    W.ev s (up _ x₀) ≤ W.ev s (up _ (.v350108 x₀ l)) ∧ ∀ x ∈ l, W.ev s (up _ x) ≤ W.ev s (up _ (.v350108 x₀ l)) := by
  simp only [w380013.w051246]; exact (w689164.w945229 _).1 le_rfl

private theorem w380013.w705482 (t : w036615 R.n → ℝ≥0) : (s.M R.n).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ := by
  simp only [w816080.M]
  refine W.corner t _ fun β => (((w689164.w940768 W.val).1 le_rfl).2 _
    (List.mem_map.2 ⟨β, Finset.mem_toList.2 (Finset.mem_univ β), rfl⟩)).trans ?_
  rw [w689164.w148012, w689164.w328088, w689164.w328088]; exact inf_le_right

private def v414455 {n : ℕ} (x : v995607 (w300491 v998482) n) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.v010796
private theorem w055572 {α : Type} (q : α → Prop) (x y : w689164 α) : (x ⊓ y).v783589 q ↔ x.v783589 q ∧ y.v783589 q := Iff.rfl
private theorem w171544 {n : ℕ} (β : w036615 n) (α : ℝ) : v414455 (w816080.w907786 n β α : v995607 (w300491 v998482) n) :=
  ⟨rfl, le_rfl, .inl fun h => by simpa [w816080.w907786] using congrFun h β⟩
private theorem w503276 {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : w036615 n, β.v153197 = l := by
  cases l using Fin.lastCases with
  | last => exact ⟨none, rfl⟩
  | cast i => exact ⟨some (i, ⟨0, hn⟩), rfl⟩
private theorem w580641 {n : ℕ} (hn : 0 < n) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    v414455 (s.v036057 n ω γ : v995607 (w300491 v998482) n) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hω
  obtain ⟨β, rfl⟩ := w503276 hn l
  exact ⟨rfl, zero_le, .inr fun h => hl (by simpa [w816080.v036057] using congrFun h β)⟩
private theorem w819416 (n : ℕ) : (s.M n : w689164 (v995607 (w300491 v998482) n)).v783589 v414455 := by
  simp only [w816080.M, w689164.w681540, w689164.w902125, List.mem_map, Finset.mem_toList]
  refine ⟨w171544 _ _, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨w171544 _ _, rfl, zero_le, .inr fun h => by simpa using congrFun h β⟩
private theorem w810520 {n : ℕ} (hn : 0 < n) : (s.v129527 n : w689164 (v995607 (w300491 v998482) n)).v783589 v414455 := by
  refine (w055572 _ _ _).2 ⟨w819416 s n, ?_⟩
  simp only [w689164.w103885, w689164.w902125, List.mem_map, Finset.mem_toList]
  exact ⟨w580641 s hn one_ne_zero 1, by rintro _ ⟨β, -, rfl⟩; exact w171544 _ _⟩

private theorem w380013.w889984 {z} (hz : w668408 R τ z) {x : w689164 (v995607 (w300491 v998482) R.n)} (hx : x.v783589 v414455) :
    x.eval W.val ∈ W.Tight z := by
  refine w689164.v783589.v132512 W.val (W.w698216 z hz) (W.w372948 z hz) (hx.mono ?_)
  rintro ⟨y, s, t, β⟩ ⟨rfl, hst, hp⟩
  have := W.w071996 ⟨z, s, t, β⟩ hz hp
  rwa [W.val_inv z s t β hz hst] at this
private theorem w380013.w097836 (hn : 0 < R.n) {z} (hz : w668408 R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.val (s.w305471 R.n z T θ) ∈ W.Tight z := by
  obtain ⟨l, hl⟩ := hT
  obtain ⟨β, hβ⟩ := w503276 hn l
  exact W.w071996 (s.w305471 R.n z T θ) hz (.inl fun h => by simpa [w816080.w305471, hβ, hl] using congrFun h β)
private theorem w430026 (hτ : ∀ l, 0 < τ l) : w668408 R τ 0 := by
  convert w755063 R hτ 0 using 1

variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g)
include hu hg

private theorem w380013.w632924 {S S' : W.𝔏} (h : S ≤ S') : W.w899098 u g S S' ≤ 0 :=
  (W.w101339 u g S S' hu hg).trans (by rw [w919496.w644840 h, mul_zero])

end w820043

section
variable {τ : Fin 7 → ℝ≥0} (W : w380013 X R τ) (s : w816080) (hτ : ∀ l, 0 < τ l) (hn : 0 < R.n)
include hτ hn

set_option linter.unusedSectionVars false in
theorem w380013.w345922 {z} (hz : w668408 R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.ev s (.atom (.t z T θ)) ∈ W.Tight z := by
  rw [W.w053457]; simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088]
  exact W.w698216 z hz _ (W.w372948 z hz _ (W.w889984 hz (w819416 s _)) _ (W.w097836 s hn hz hT θ)) _
    (W.w889984 hz (w810520 s hn))

set_option linter.unusedSectionVars false in
theorem w380013.w308451 {z} (hz : w668408 R τ z) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    W.ev s (.atom (.c ω γ)) ∈ W.Tight z := by
  rw [W.w053457]; simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088]
  exact W.w698216 z hz _ (W.w372948 z hz _ (W.w889984 hz (w819416 s _)) _
    (W.w889984 (x := .atom _) hz (w580641 s hn hω γ))) _ (W.w889984 hz (w810520 s hn))

theorem w380013.w650377 {x : w689164 (w667447 (w300491 ℤ))} (hx : x.v783589 w667447.v364617) : W.ev s (up _ x) ∈ W.Tight 0 := by
  have h0 : w668408 R τ 0 := w430026 hτ
  rw [W.w051246]
  refine w689164.v783589.v132512 _ (W.w698216 0 h0) (W.w372948 0 h0) (hx.mono ?_)
  rintro (⟨y, T, θ⟩ | ⟨ω, γ⟩) h
  · have := W.w345922 s hτ hn (w755063 R hτ y) h.1 θ
    rwa [W.w968830] at this
  · obtain ⟨l, hl⟩ := h.2.1
    exact W.w308451 s hτ hn h0 (fun h' => by simp [h'] at hl) γ

theorem w380013.w301638 {u g z} (θ : ℝ) (hu : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R)
    (h2 : 2 * (v921748.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : w668408 R τ z) (e : z 6 = w220534 u) :
    W.w899098 u (g * s.N) (W.ev s (.atom (.t z {6} θ))) (W.ev s (up _ (w016332.o (g + θ)))) ≤ 0 := by
  have h0 : w668408 R τ 0 := w430026 hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.w161285.le
  have w727708 : (s.w305471 R.n (0 : w300491 v998482) {6} (g + θ)) =
      ⟨0, (s.w305471 R.n z {6} θ).s, 0, (s.w305471 R.n z {6} θ).β - g * s.N⟩ := by
    simp only [w816080.w305471, v995607.mk.injEq, true_and]; ring
  have hcon := W.con u (g * s.N) z (s.w305471 R.n z {6} θ).s (s.w305471 R.n z {6} θ).β hu hd h2 hg' hz e
    (fun b => by simp [w816080.w305471])
  rw [← w727708] at hcon
  rw [w983241, W.w053457, W.w053457]; simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088]
  set M := (s.M R.n).eval W.val
  set O := (s.v129527 R.n).eval W.val
  set A := W.val (s.w305471 R.n z {6} θ)
  set B := W.val (s.w305471 R.n (0 : w300491 v998482) {6} (g + θ))
  have w412504 : ∀ z, w668408 R τ z → M ∈ W.Tight z := fun z hz => W.w889984 hz (w819416 s _)
  have w563421 : A ∈ W.Tight z := W.w097836 s hn hz (Finset.singleton_nonempty 6) θ
  have w144969 : B ∈ W.Tight 0 := W.w097836 s hn h0 (Finset.singleton_nonempty 6) _
  have w456038 := W.w315026 u _ z (M ⊓ B ⊔ O) hu hg' hz _ (W.w372948 z hz _ (w412504 z hz) _ w563421) _ (W.w889984 hz (w810520 s hn))
  have w475049 := w380013.w632924 hu hg' (le_sup_right : O ≤ M ⊓ B ⊔ O)
  have w303567 := W.w699220 u _ (M ⊓ A) (M ⊓ B) (M ⊓ B ⊔ O) hu hg'
  have w824431 := w380013.w632924 hu hg' (le_sup_left : M ⊓ B ≤ M ⊓ B ⊔ O)
  have w353047 := W.w144267 u _ 0 (M ⊓ A) hu hg' h0 _ (w412504 0 h0) _ w144969
  have w629055 := w380013.w632924 hu hg' (inf_le_left : M ⊓ A ≤ M)
  have w839076 := W.w699220 u _ (M ⊓ A) A B hu hg'
  have w670006 := w380013.w632924 hu hg' (inf_le_right : M ⊓ A ≤ A)
  have w533221 : W.w899098 u (g * s.N) A B ≤ 0 := hcon
  linarith

omit hτ hn in
theorem w380013.w903259 (x : w689164 (w667447 (w300491 v998482))) : W.ev s x ≤ (s.M R.n).eval W.val := by
  have hO : (s.v129527 R.n).eval W.val ≤ (s.M R.n).eval W.val := by
    simp only [w816080.v129527, w689164.w148012]; exact inf_le_left
  induction x with
  | atom a =>
    rw [W.w053457]
    cases a <;> simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088] <;> exact sup_le inf_le_left hO
  | sup x y hx hy => exact (W.w135858 s x y).trans_le (sup_le hx hy)
  | inf x y hx hy =>
    have e : W.ev s (x ⊓ y) = W.ev s x ⊓ W.ev s y := by simp [w380013.ev, w689164.w198461, w689164.w148012]
    exact e.trans_le (inf_le_of_left_le hx)

private theorem w380013.v485645 {u g z} (θ : ℝ) (hu : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R)
    (h2 : 2 * (v921748.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : w668408 R τ z) (e : z 6 = w220534 u) {S S' H P K : W.𝔏} {r ρ : ℝ}
    (w014643 : S' ∈ W.Tight z) (w040587 : H ∈ W.Tight z) (w801325 : P ∈ W.Tight 0) (h₁ : w919496.rel S (S' ⊔ H) ≤ r)
    (h₂ : w919496.rel S' P ≤ ρ) (h₃ : w919496.rel S' (W.ev s (.atom (.t z {6} θ))) ≤ r) (w678707 : H ≤ K)
    (w642604 : P ⊓ W.ev s (up _ (w016332.o (g + θ))) ≤ K) :
    W.w899098 u (g * s.N) S K ≤ (v921748.fin u).depth R * (g * s.N) * (2 * r + ρ) := by
  have h0 : w668408 R τ 0 := w430026 hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.w161285.le
  have w579870 : 0 ≤ (v921748.fin u).depth R * (g * s.N) := mul_nonneg hd.le hg'
  set T := W.ev s (.atom (.t z {6} θ))
  set O := W.ev s (up _ (w016332.o (g + θ)))
  have w269608 : O ∈ W.Tight 0 := by
    simp only [O, w983241]; exact W.w345922 s hτ hn h0 (Finset.singleton_nonempty 6) _
  have b : ∀ {X Y : W.𝔏} {t : ℝ}, w919496.rel X Y ≤ t → W.w899098 u (g * s.N) X Y ≤ (v921748.fin u).depth R * (g * s.N) * t :=
    fun h => (W.w101339 u _ _ _ hu hg').trans (mul_le_mul_of_nonneg_left h w579870)
  have w456038 := W.w699220 u _ S (S' ⊔ H) K hu hg'
  have w475049 := W.w315026 u _ z K hu hg' hz _ w014643 _ w040587
  have w303567 := w380013.w632924 hu hg' w678707
  have w824431 := W.w699220 u _ S' (P ⊓ O) K hu hg'
  have w353047 := w380013.w632924 hu hg' w642604
  have w629055 := W.w144267 u _ 0 S' hu hg' h0 _ w801325 _ w269608
  have w839076 := W.w699220 u _ S' T O hu hg'
  have w670006 := W.w301638 s hτ hn θ hu hd h2 hg hz e
  have := b h₁; have := b h₂; have := b h₃
  linarith

omit hτ hn in
private theorem w380013.v009028 {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ} {z} {ω : Fin 7 → ℝ≥0} {γ ρ : ℝ}
    {x y : w689164 (w667447 (w300491 v998482))} (hu : ∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f)
    (w821279 : Pairwise fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f'))) (hz : w668408 R τ z)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (w322938 : ω ≠ 0) (w331914 : 0 ≤ γ) (hγ : γ < ∑ f, (v921748.fin (u f)).depth R * g f)
    (w370229 : W.ev s x ∈ W.Tight z) (ty : W.ev s y ∈ W.Tight 0) (cut : W.ev s (.atom (.c ω γ)) ≤ W.ev s y)
    (w683356 : ∀ f, W.w899098 (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ (v921748.fin (u f)).depth R * (g f * s.N) * ρ) :
    w919496.rel (W.ev s x) (W.ev s y) ≤
      (∑ f, (v921748.fin (u f)).depth R * g f) / (∑ f, (v921748.fin (u f)).depth R * g f - γ) * ρ := by
  set D := ∑ f, (v921748.fin (u f)).depth R * g f
  have hN := s.w161285
  have w469651 : (W.ev s x ⊔ W.ev s y) ⊓ W.val ⟨0, 0, fun β => ω β.v153197, γ * s.N⟩ ≤ W.ev s y := by
    refine le_trans ?_ cut
    rw [W.w053457]; simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088]
    exact le_sup_of_le_left (inf_le_inf_right _ (sup_le (W.w903259 s x) (W.w903259 s y)))
  have key := W.w764300 u (fun f => g f * s.N) z ω (γ * s.N) (W.ev s x) (W.ev s y)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 hN.le⟩) w821279 hz hω w322938 (mul_nonneg w331914 hN.le) w370229 ty
    ((W.w903259 s x).trans (W.w705482 s _)) w469651
  have hsum : ∑ f, (v921748.fin (u f)).depth R * (g f * s.N) = D * s.N := by
    simp only [D, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
  have w974735 : ∑ f, W.w899098 (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ D * s.N * ρ := by
    calc _ ≤ ∑ f, (v921748.fin (u f)).depth R * (g f * s.N) * ρ := Finset.sum_le_sum fun f _ => w683356 f
      _ = D * s.N * ρ := by rw [← Finset.sum_mul, hsum]
  rw [hsum] at key
  have hk := key.trans w974735
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact le_of_mul_le_mul_right (by linarith) hN

end

section w731238
variable {k : w016332} (hk : k.w244226)
include hk
omit hk in
private theorem w361564 : v122109.Nonempty := ⟨0, by simp [v122109]⟩
omit hk in
private theorem w661850 {z : w300491 ℤ} {T : Finset (Fin 7)} (hT : T.Nonempty) {θ : ℝ} (h : 0 ≤ θ) :
    (w689164.atom (w667447.t z T θ)).v783589 w667447.v364617 := ⟨hT, h⟩
private theorem w319136 : (k.h (V := w300491 ℤ)).v783589 w667447.v364617 :=
  ⟨fun l => by fin_cases l <;> simp [w016332.w649723], ⟨4, by norm_num [w016332.w649723]⟩, hk.θ.le⟩
private theorem w786758 (v : Fin 3) (e : ℕ) : (k.a v e).v783589 w667447.v364617 := by
  simp only [w016332.a, w689164.w103885, List.mem_map]
  refine ⟨w661850 w361564 (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact w661850 w361564 (by linarith [hk.θ])
private theorem w290836 (v : Fin 3) : (k.d v).v783589 w667447.v364617 := by
  simp only [w016332.d, w689164.w103885, List.mem_map]
  refine ⟨w661850 Finset.univ_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact w661850 Finset.univ_nonempty (by linarith [hk.θ])
private theorem w058332 : k.k₁.v783589 w667447.v364617 := by
  simp only [w016332.k₁, w689164.w103885, List.mem_map, Finset.mem_toList]
  refine ⟨⟨w319136 hk, fun l => by fin_cases l <;> simp [w016332.w₁, hk.w230125.2, hk.w683657.2], ⟨1, by simpa [w016332.w₁] using hk.w683657.1.le⟩,
    hk.γ₁⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := (Finset.mem_filter.1 hq).2
  exact ⟨w786758 hk _ _, w661850 (Finset.singleton_nonempty 6) (by linarith [hk.θ])⟩
private theorem w462889 : k.k₂.v783589 w667447.v364617 := by
  simp only [w016332.k₂, w689164.w103885, List.mem_map]
  refine ⟨⟨w319136 hk, fun l => by fin_cases l <;> simp [w016332.w₂, hk.w230125.2, hk.w683657.2], ⟨1, by simpa [w016332.w₂] using hk.w683657.1.le⟩,
    hk.γ₂.1⟩, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨⟨w058332 hk, w290836 hk v⟩, w661850 (Finset.singleton_nonempty 6) (by linarith [hk.θ, hk.γ₂.1, hk.γ₂.2])⟩
private theorem w282656 (l : Fin 7) : 0 < k.τ l := by
  have := hk.w230125.1; have := hk.w683657.1
  fin_cases l <;> simp [w016332.τ] <;> first | assumption | exact lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 2) ‹_›
omit hk in
private theorem w556591 : (k.τ 6 : ℝ) = 3 / 2 := by norm_num [w016332.τ]
omit hk in
private theorem w019405 : w016332.w649723 ≠ 0 := fun h => by simpa [w016332.w649723] using congrFun h 4
private theorem w686074 : k.w₁ ≠ 0 := fun h => by
  have := hk.w683657.1; have h1 := congrFun h 1; simp [w016332.w₁] at h1; simp [h1] at this
private theorem w809480 : k.w₂ ≠ 0 := fun h => by
  have := hk.w683657.1; have h1 := congrFun h 1; simp [w016332.w₂] at h1; simp [h1] at this

end w731238

section w487288
variable {τ : Fin 7 → ℝ≥0} (W : w380013 X R τ) (s : w816080) (k : w016332)

private theorem w380013.w727369 : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₁ k.γ₁)) ≤ W.ev s (up _ k.k₁) ∧ ∀ q ∈ k.types,
    W.ev s (up _ (k.a q.1 q.2)) ⊓ W.ev s (up _ (w016332.o (k.g q.2 + 4 * k.θ))) ≤ W.ev s (up _ k.k₁) := by
  have := W.w641268 s (k.h ⊔ .atom (.c k.w₁ k.γ₁))
    (k.types.toList.map fun q => k.a q.1 q.2 ⊓ w016332.o (k.g q.2 + 4 * k.θ))
  refine ⟨by have h1 := this.1; rw [w380013.w336725] at h1; exact h1, fun q hq => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
  rwa [w380013.w602809] at this

private theorem w380013.w107250 : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₂ k.γ₂)) ≤ W.ev s (up _ k.k₂) ∧ ∀ v ∈ [(1 : Fin 3), 2],
    W.ev s (up _ (k.k₁ ⊓ k.d v)) ⊓ W.ev s (up _ (w016332.o (k.g₂ + 2 * k.θ))) ≤ W.ev s (up _ k.k₂) := by
  have := W.w641268 s (k.h ⊔ .atom (.c k.w₂ k.γ₂))
    ([(1 : Fin 3), 2].map fun v => k.k₁ ⊓ k.d v ⊓ w016332.o (k.g₂ + 2 * k.θ))
  refine ⟨by have h1 := this.1; rw [w380013.w336725] at h1; exact h1, fun v w573381 => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨v, w573381, rfl⟩)
  rwa [w380013.w602809] at this

end w487288

private theorem w143184.w847157 (h : w839332 R δ a b c) {r₀ : ℕ} (F : w143184 R r₀ a b c) (f : F.ι) (i : ℕ) :
    0 < F.u f i ∧ F.u f i ≤ c i := by
  have key : ∀ v : Fin 3, 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
    have := h.pos i; have := h.add i
    intro v; fin_cases v <;> simp <;> omega
  obtain ⟨hp, hle⟩ := key (F.v f)
  rw [F.eq f i] at hp hle
  have he := (F.he f).1
  have hu : 0 < F.u f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by omega), zero_mul] at hp; omega
  have hu' : 0 < F.u' f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; omega
  refine ⟨hu, le_trans ?_ hle⟩
  calc F.u f i ≤ F.u f i ^ F.e f := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ hu'

variable (h : w839332 R δ a b c) {k : w016332} (hk : k.w244226) (ha : (v921748.fin a).depth R < k.w230125) (F : w143184 R k.r₀ a b c)
  (hn : 0 < R.n) (W : w380013 X R k.τ)
include h hk ha hn

theorem w739276 (hγ : k.γ₁ < ∑ f, (v921748.fin (F.u f)).depth R * k.g (F.e f)) : ∃ C ≥ 0, ∀ (s : w816080) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.w140197 F, w919496.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    w919496.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r := by
  have hτ := w282656 hk
  obtain ⟨h₁, -, hf, -⟩ := w068832 h hk ha F
  set g' : F.ι → ℝ := fun f => max (k.g (F.e f)) 0
  set D := ∑ f, (v921748.fin (F.u f)).depth R * g' f
  have hD : k.γ₁ < D := hγ.trans_le (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (F.ok f).2.le)
  have := hk.γ₁
  refine ⟨D / (D - k.γ₁) * 3, mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num),
    fun s r _ hq => ?_⟩
  have w683356 : ∀ f, W.w899098 (F.u f) (g' f * s.N) (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤
      (v921748.fin (F.u f)).depth R * (g' f * s.N) * (2 * r + r) := by
    intro f
    rcases lt_or_ge 0 (k.g (F.e f)) with hg | hg
    · rw [show g' f = k.g (F.e f) from max_eq_left hg.le]
      have hp : ∀ q ∈ k.w042858 F f, w919496.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
        simp only [w016332.w140197, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
        exact .inl (.inl ⟨f, ⟨Finset.mem_univ _, hg⟩, hq'⟩))
      have w578199 := (h.w501957 (w143184.w847157 h F f)).2.2.1
      have hmem : (F.v f, F.e f) ∈ k.types := by simp [w016332.types, (F.he f).1, (F.he f).2, hg]
      refine W.v485645 s hτ hn (3 * k.θ + k.θ) (F.ok f).1 (F.ok f).2 (by rw [w556591]; linarith) hg.le (hf f) rfl
        (S' := W.ev s (.atom (.t (w733844 a b (F.u f) (F.u' f)) v122109 (3 * k.θ + k.θ)))) (H := W.ev s k.h)
        (P := W.ev s (up _ (k.a (F.v f) (F.e f))))
        (W.w345922 s hτ hn (hf f) w361564 _) (W.w308451 s hτ hn (hf f) w019405 _)
        (W.w650377 s hτ hn (w786758 hk _ _)) ?_
        (hp (.atom (.t (w733844 a b (F.u f) (F.u' f)) v122109 (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))) (by simp [w016332.w042858]))
        (hp (.atom (.t (w733844 a b (F.u f) (F.u' f)) v122109 (3 * k.θ + k.θ)),
          .atom (.t (w733844 a b (F.u f) (F.u' f)) {6} (3 * k.θ + k.θ))) (by simp [w016332.w042858]))
        (le_sup_left.trans (W.w727369 s k).1) ?_
      · simpa only [w380013.w135858] using
          hp (k.S₁ a b, .atom (.t (w733844 a b (F.u f) (F.u' f)) v122109 (3 * k.θ + k.θ)) ⊔ k.h) (by simp [w016332.w042858])
      · rw [show k.g (F.e f) + (3 * k.θ + k.θ) = k.g (F.e f) + 4 * k.θ by ring]
        have h4 := (W.w727369 s k).2 (F.v f, F.e f) hmem
        exact h4
    · rw [show g' f = 0 from max_eq_right hg]; simpa using W.w101339 (F.u f) 0 (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) (F.ok f).1 le_rfl
  have hω : ∀ l, k.w₁ l = k.τ l ∨ k.w₁ l = 0 ∧ z₁ a b l = 0 := by
    intro l; fin_cases l <;> simp [w016332.w₁, w016332.τ, z₁]
  have := W.v009028 s (u := F.u) (g := g') (fun f => ⟨(F.ok f).1, le_max_right _ _⟩) F.w821279 h₁ hω (w686074 hk) hk.γ₁
    hD (W.w345922 s hτ hn h₁ w361564 _) (W.w650377 s hτ hn (w058332 hk))
    (le_sup_right.trans (W.w727369 s k).1) w683356
  calc _ ≤ _ := this
    _ = _ := by ring

theorem w089215 {C : ℝ} (hC : 0 ≤ C) : ∃ C' ≥ 0, ∀ (s : w816080) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.w140197 F, w919496.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    w919496.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r →
    w919496.rel (W.ev s (k.v761359 a b).1) (W.ev s (k.v761359 a b).2) ≤ C' * r := by
  have hτ := w282656 hk
  obtain ⟨-, h₂, -, w573381⟩ := w068832 h hk ha F
  obtain ⟨w155131, w638869, w271599, w685942, w073100⟩ := h.w683356
  have w880602 := hk.γ₂
  have hg₂ : 0 ≤ k.g₂ := w880602.1.trans w880602.2.le
  refine ⟨k.g₂ / (k.g₂ - k.γ₂) * (4 + C), mul_nonneg (div_nonneg hg₂ (by linarith)) (by linarith),
    fun s r _ hq w313712 => ?_⟩
  have w557508 : ∀ v ∈ [(1 : Fin 3), 2], (v921748.fin (![a, b, c] v)).v364617 R → (v921748.fin (![a, b, c] v)).depth R = 1 / 2 →
      W.w899098 (![a, b, c] v) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
        (v921748.fin (![a, b, c] v)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro v hv' hu hd
    have hp : ∀ q ∈ k.w524751 a b c v, w919496.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [w016332.w140197, hq'])
    set w317680 : w689164 (w667447 (w300491 v998482)) := .atom (.t (w011396 a b (![a, b, c] v)) Finset.univ (k.θ + k.θ))
    set T := W.ev s w317680
    have hK₁ : w919496.rel T (W.ev s (up _ k.k₁)) ≤ r + C * r := by
      have w105579 : w919496.rel T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) ≤ r := by
        have := hp (w317680, .atom (.t (z₁ a b) v122109 (k.θ + k.θ + k.θ)) ⊔ k.h) (by simp [w317680, w016332.w524751])
        rwa [w380013.w135858, show k.θ + k.θ + k.θ = 3 * k.θ by ring] at this
      have hh : w919496.rel (W.ev s k.h) (W.ev s (up _ k.k₁)) = 0 :=
        w919496.w644840 (le_sup_left.trans (W.w727369 s k).1)
      linarith [w919496.w668624 T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) (W.ev s (up _ k.k₁)),
        w919496.w055940 (W.ev s (k.S₁ a b)) (W.ev s k.h) (W.ev s (up _ k.k₁))]
    refine W.v485645 s hτ hn (k.θ + k.θ) hu (by rw [hd]; norm_num) (by rw [w556591, hd]; norm_num) hg₂ (w573381 v) rfl
      (S' := T) (H := W.ev s k.h) (P := W.ev s (up _ (k.k₁ ⊓ k.d v)))
      (W.w345922 s hτ hn (w573381 v) Finset.univ_nonempty _) (W.w308451 s hτ hn (w573381 v) w019405 _)
      (W.w650377 s hτ hn ⟨w058332 hk, w290836 hk v⟩) ?_ ?_
      (hp (w317680, .atom (.t (w011396 a b (![a, b, c] v)) {6} (k.θ + k.θ))) (by simp [w317680, w016332.w524751]))
      (le_sup_left.trans (W.w107250 s k).1) ?_
    · simpa only [w380013.w135858] using hp (k.S₂ a b, w317680 ⊔ k.h) (by simp [w317680, w016332.w524751])
    · rw [w380013.w602809]
      linarith [w919496.w449074 T (W.ev s (up _ k.k₁)) (W.ev s (up _ (k.d v))),
        hp (w317680, up _ (k.d v)) (by simp [w317680, w016332.w524751])]
    · rw [show k.g₂ + (k.θ + k.θ) = k.g₂ + 2 * k.θ by ring]
      exact (W.w107250 s k).2 v hv'
  let u : Fin 2 → ℕ → ℕ := ![b, c]
  have hD : ∑ f, (v921748.fin (u f)).depth R * k.g₂ = k.g₂ := by
    simp [Fin.sum_univ_two, u, w271599, w685942]; ring
  have w821279 : Pairwise fun f f' : Fin 2 => (v921748.fin (u f)).w712102 R (.fin (u f')) := by
    have w958220 : (v921748.fin c).w712102 R (.fin b) := by simp only [v921748.w712102] at w073100 ⊢; exact w073100.mono fun i h => h.symm
    intro f f' w713276; fin_cases f <;> fin_cases f' <;> simp_all [u]
  have hω : ∀ l, k.w₂ l = k.τ l ∨ k.w₂ l = 0 ∧ z₂ a b l = 0 := by
    intro l; fin_cases l <;> simp [w016332.w₂, w016332.τ, z₂]
  have w683356 : ∀ f, W.w899098 (u f) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
      (v921748.fin (u f)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro f; fin_cases f
    · exact w557508 1 (by simp) w155131 w271599
    · exact w557508 2 (by simp) w638869 w685942
  have := W.v009028 s (u := u) (g := fun _ => k.g₂) (fun f => ⟨by fin_cases f <;> assumption, hg₂⟩) w821279 h₂ hω
    (w809480 hk) w880602.1 (by rw [hD]; exact w880602.2) (W.w345922 s hτ hn h₂ Finset.univ_nonempty _)
    (W.w650377 s hτ hn (w462889 hk)) (le_sup_right.trans (W.w107250 s k).1) w683356
  rw [hD] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end w357961.w560388
