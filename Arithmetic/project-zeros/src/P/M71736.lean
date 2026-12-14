module

public import P.M01645
public import P.M90789
public import P.M62594
public import P.M90421
public import P.M21425

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w920300.v476373.w671407
open w357961 w357961.w080701 w357961.w560388 w903466 w883580

def v512875 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) : ℕ → ℝ → ℝ≥0 := ∑ l ∈ C, a (l, τ)

theorem w766385 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) (m : ℕ) (μ : ℝ) :
    v512875 a C τ m μ = ∑ l ∈ C, a (l, τ) m μ := by
  simp [v512875, Finset.sum_apply]

theorem w090531 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : C ⊆ C') (τ : T) (m : ℕ)
    (μ : ℝ) : v512875 a C τ m μ ≤ v512875 a C' τ m μ := by
  rw [w766385, w766385]
  exact Finset.sum_le_sum_of_subset h

theorem w129481 {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : Disjoint C C')
    (τ : T) : v512875 a (C ∪ C') τ = v512875 a C τ + v512875 a C' τ := by
  simp only [v512875]
  exact Finset.sum_union h

theorem w538534 {n : ℕ} {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i))
    (C : Finset κ) (τ : T) : w849085 n (v512875 a C τ) := by
  unfold v512875
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := ha (k, τ)
    obtain ⟨g1, ⟨B, hB⟩, w731638, w969539⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (w731638 m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, w969539 m hm, add_zero]

theorem w750216 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {Y : w131897 → σ → ZMod m}
    (h : w369767 Y) (α : σ) : w369767 fun ω => Y ω α :=
  ((w834876 (E := fun α ω => Y ω α)).1 h).1 α

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

include S in
theorem w276353 [NeZero (p ^ n)] {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {c : ℕ → ℝ → ℝ≥0}
    (hc : w849085 n c) : w883580.Cone.v376252 p n 0 c = 0 := by
  have h0 : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rw [← w883580.Cone.w789026 S h0 hc hE, w883580.Cone.w549911 S hE, w468558]

include S in
theorem w674848 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, w849085 n (a i)) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (C : Finset κ) (τ : T)
    {c : ℕ → ℝ → ℝ≥0} (hc : w849085 n c) :
    w883580.Cone.v376252 p n (v512875 a C τ) c = ∑ l ∈ C, w883580.Cone.v376252 p n (a (l, τ)) c := by
  induction C using Finset.induction_on with
  | empty => simpa [v512875] using w276353 S hE hc
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have h := w883580.w492283 (p := p) (ha (k, τ)) (w538534 a ha s τ) hc
    have he : v512875 a (insert k s) τ = fun i μ => a (k, τ) i μ + v512875 a s τ i μ := by
      funext i μ
      simp [v512875, Finset.sum_insert hk, Finset.sum_apply]
    rw [he]
    exact h

include S in
theorem w720843 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, w849085 n (a i)) (w118788 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (C C' : Finset κ) (τ : T) :
    w883580.Cone.v376252 p n (v512875 a C τ) (v512875 a C' τ) = ∑ l ∈ C ∩ C', w883580.Cone.v376252 p n (a (l, τ)) (a (l, τ)) := by
  rw [w674848 S a ha hE C τ (w538534 a ha C' τ), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w883580.w571144, w674848 S a ha hE C' τ (ha (l, τ))]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem l h fun l' _ w713276 => w118788 l' l τ w713276
  · exact Finset.sum_eq_zero fun l' hl' => w118788 l' l τ fun e => h (e ▸ hl')

theorem w557115 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i))
    (w118788 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → w131897 → ZMod (p ^ n)} (hE : ∀ τ, w369767 (E τ)) {Y : w131897 → κ × T → ZMod (p ^ n)} (hY : w369767 Y)
    (C C' : κ × T → Finset κ) :
    w530770 (w883580.Cone.v896483 S n (fun α => v512875 a (C α) α.2) Y) (w883580.Cone.v896483 S n (fun α => v512875 a (C' α) α.2) Y) =
      ∑ α : κ × T, ∑ l ∈ C α ∩ C' α, w883580.Cone.v376252 p n (a (l, α.2)) (a (l, α.2)) := by
  rw [w883580.Cone.w241033 S (fun α => w538534 a ha _ _) (fun α => w538534 a ha _ _) hY]
  exact Finset.sum_congr rfl fun α _ => w720843 S a ha w118788 (hE α.2) _ _ _

include S in
theorem w303070 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, w849085 n (a i)) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (C : Finset κ) (τ : T) :
    w883580.Cone.v296260 p n (v512875 a C τ) = ∑ l ∈ C, w883580.Cone.v296260 p n (a (l, τ)) := by
  induction C using Finset.induction_on with
  | empty =>
    have h0 : v512875 a (∅ : Finset κ) τ = 0 := by simp [v512875]
    rw [Finset.sum_empty, ← w883580.Cone.w611898 S (w538534 a ha ∅ τ) hE, h0, w883580.Cone.w549911 S hE, w087532]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have hx := w883580.Cone.w005909 S (ha (k, τ))
    have hy := w883580.Cone.w005909 S (w538534 a ha s τ)
    have he : v512875 a (insert k s) τ = a (k, τ) + v512875 a s τ := by simp [v512875, Finset.sum_insert hk]
    rw [← w883580.Cone.w611898 S (w538534 a ha _ τ) hE, he, w883580.Cone.w890105 S (ha _) (w538534 a ha s τ) hE,
      ← w883580.Cone.w611898 S (ha (k, τ)) hE, ← w883580.Cone.w611898 S (w538534 a ha s τ) hE]
    have h2 := (w883580.Cone.w095176 hE id [w255659 S n (a (k, τ)) E, w255659 S n (v512875 a s τ) E] (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      exacts [hx.eqv.v062926 hE, hy.eqv.v062926 hE])).2
    simpa using h2

theorem w101297 [NeZero (p ^ n)] {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : w369767 Z)
    {c : ℕ → ℝ → ℝ≥0} (hc : w849085 n c) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (w478534 : w704569 E Z) :
    w530770 (w851296 W Z) (w255659 S n c E) = w883580.Cone.v296260 p n c := by
  obtain ⟨m, Y, w676859, h1, h2⟩ := w883580.Cone.w154760 w512847 hE w478534
  rw [w715882 h2 h1]
  exact w883580.Cone.w186632 S hc hE w676859

theorem w009962 [NeZero (p ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, w849085 n (A α)) (hB : ∀ α, w849085 n (B α)) {Y Y' : w131897 → σ → ZMod (p ^ n)} (hY : w369767 Y)
    (hY' : w369767 Y') : 0 ≤ w530770 (w883580.Cone.v896483 S n A Y) (w883580.Cone.v896483 S n B Y') := by
  have hP : w406324 (w883580.Cone.v896483 S n A Y) := (w883580.Cone.w320221 S hA hY).w982659 hY.1
  show 0 ≤ w530770 _ (w381257 Finset.univ fun α => w255659 S n (B α) fun ω => Y' ω α)
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (w357961.w080701.w667358 (w883580.Cone.v896483 S n A Y) Finset.univ
    fun α => w255659 S n (B α) fun ω => Y' ω α)
  rw [w044525]
  exact w883580.Cone.w086207 S (hB α) (w750216 hY' α) hP

theorem w751799 {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] (k : κ) (f : T → ℝ) :
    ∑ α : κ × T, (if α.1 = k then 0 else f α.2) + ∑ τ, f τ = (Fintype.card κ : ℝ) * ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i : κ, ∑ τ, (if i = k then (0 : ℝ) else f τ) = (∑ τ, f τ) - if i = k then ∑ τ, f τ else 0 := by
    intro i
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end w920300.v476373.w671407
