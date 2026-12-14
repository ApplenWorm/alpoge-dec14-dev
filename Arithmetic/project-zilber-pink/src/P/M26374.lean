module
public import P.M59972
public import P.M39980
public import P.M90643

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701
open w357961.w080701.v724198 w357961.w080701.w063112

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem w847301 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t' : O} (h : w909024 b q t = w909024 b q t') : ι t = ι t' := by
  have h1 : w909024 b q (t - t') = 0 := by
    have e := map_sub (w074411 b q) t t'
    simp only [w011221] at e
    rw [e, h, sub_self]
  rw [w830384] at h1
  have h2 : t - t' ∈ RingHom.ker ι :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)) h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

private theorem w825512 {K : Type} [CommRing K] {ι : O →+* K} {π : O} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem w042772 {K : Type} [CommRing K] {ι : O →+* K} {s : ℕ} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N : ℕ} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hs

private theorem w553238 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {s : ℕ}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q' : ℕ} {x : w778835 D q} {l : w778835 D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (w136914 b x) = ι (w136914 b l) := by
  apply w847301 ι b hs
  funext j
  simp only [w909024, w577046, Int.cast_natCast]
  exact hx j

private theorem w847552 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (t : O) : ι (w136914 b (w909024 b q t)) = ι t :=
  w847301 ι b hq (w147857 b _)

private theorem w441625 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : w778835 D q) (t : O) : ι (w136914 b (w251105 b x t)) = ι (w136914 b x) + ι t := by
  rw [← map_add]
  apply w847301 ι b hq
  rw [w147857, w575385, w147857]
  rfl

def w606716 (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M : ℕ} (x : w778835 D N₁) (r : w778835 D ρ)
    (z : w778835 D M) : w778835 D N :=
  w909024 b N (w136914 b (w251105 b x (π * w136914 b r)) + (s : O) * w136914 b z)

theorem w271133 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (w882606 : s ∣ N₁) {x : w778835 D N₁}
    {l : w778835 D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : w778835 D ρ)
    (z : w778835 D M) : ι (w136914 b (w606716 b π s N x r z)) = ι (w136914 b l) := by
  obtain ⟨w381439, hsk⟩ := w825512 hπ
  have w624311 := w042772 hsk (show s ∣ N from ⟨M, hNM⟩)
  have w964258 := w042772 hsk w882606
  unfold w606716
  rw [w847552 ι b w624311, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    w441625 ι b w964258, map_mul, RingHom.mem_ker.mp w381439, zero_mul, add_zero]
  exact w553238 ι b hsk hx

theorem w390278 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (w882606 : s ∣ N₁) (w054901 : s ∣ ρ)
    {L : w131897 → w778835 D N} (hL : w369767 L) {X₁ : w131897 → w778835 D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : w131897 → w778835 D ρ} {Z' : w131897 → w778835 D M} (w751257 : w369767 fun ω => (R ω, Z' ω)) {Δ : Type} {W : w131897 → Δ}
    (hW : Loc W) (hi : Indep (fun ω => (R ω, Z' ω)) (fun ω => (W ω, L ω, X₁ ω)))
    (w565702 : Indep (fun ω => ι (w136914 b (L ω))) W) :
    w369767 (fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨w381439, hsk⟩ := w825512 hπ
  have w624311 := w042772 hsk (show s ∣ N from ⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := w892557.w709314 ι b hπ hNM w882606 w054901 (D := D)
  have hK : ∀ (x : w778835 D N₁) (c : w778835 D N),
      (Finset.univ.filter fun e : w778835 D ρ × w778835 D M => w606716 b π s N x e.1 e.2 = c).card =
        if ι (w136914 b c) = ι (w136914 b x) then K₀ else 0 := fun x c => hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p : Δ × w778835 D N × w778835 D N₁ => p.2.2)
  have w430777 : ∀ ω, ι (w136914 b (X₁ ω)) = ι (w136914 b (L ω)) := fun ω => w553238 ι b hsk (hX ω)
  have key : ∀ (c : w778835 D N) (w : Δ),
      v780494 (fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω) = c ∧ W ω = w) =
        (K₀ : ℝ) / Fintype.card (w778835 D ρ × w778835 D M) * v780494 (fun ω => ι (w136914 b (L ω)) = ι (w136914 b c)) *
          v780494 (fun ω => W ω = w) := by
    intro c w
    have e1 := w841384 w751257 hi (fun (w882505 : Δ × w778835 D N × w778835 D N₁) (e : w778835 D ρ × w778835 D M) =>
      w606716 b π s N w882505.2.2 e.1 e.2 = c ∧ w882505.1 = w)
    simp only at e1
    rw [e1, Fintype.expect_eq_sum_div_card]
    have e2 : ∀ e : w778835 D ρ × w778835 D M, v780494 (fun ω => w606716 b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w) =
        ∑ x : w778835 D N₁, if w606716 b π s N x e.1 e.2 = c then v780494 (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro e
      have hA : Loc fun ω => w606716 b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w :=
        (hX₁.v908891 hW).comp (fun p => w606716 b π s N p.1 e.1 e.2 = c ∧ p.2 = w)
      rw [w658072 hA hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · exact w063112.w262259 fun ω => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2]; exact hx, h.1⟩, h.2⟩⟩
      · exact w030168 fun ω h => hx (by rw [← h.2]; exact h.1.1)
    simp_rw [e2]
    rw [Finset.sum_comm]
    have w694113 : ∀ x : w778835 D N₁, (∑ e : w778835 D ρ × w778835 D M,
        if w606716 b π s N x e.1 e.2 = c then v780494 (fun ω => W ω = w ∧ X₁ ω = x) else 0) =
          if ι (w136914 b c) = ι (w136914 b x) then (K₀ : ℝ) * v780494 (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK x c]
      split_ifs <;> simp
    simp_rw [w694113]
    have hA' : Loc fun ω => ι (w136914 b (L ω)) = ι (w136914 b c) ∧ W ω = w :=
      (hL.1.v908891 hW).comp (fun p => ι (w136914 b p.1) = ι (w136914 b c) ∧ p.2 = w)
    have w033666 : (∑ x : w778835 D N₁, if ι (w136914 b c) = ι (w136914 b x) then (K₀ : ℝ) * v780494 (fun ω => W ω = w ∧ X₁ ω = x)
        else 0) = K₀ * v780494 (fun ω => ι (w136914 b (L ω)) = ι (w136914 b c) ∧ W ω = w) := by
      rw [w658072 hA' hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · congr 1
        refine w063112.w262259 fun ω => ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [← w430777 ω, h.2]
        exact hx.symm
      · have h0 : v780494 (fun ω => (ι (w136914 b (L ω)) = ι (w136914 b c) ∧ W ω = w) ∧ X₁ ω = x) = 0 :=
          w030168 fun ω h => hx (by rw [← h.2, w430777 ω]; exact h.1.1.symm)
        rw [h0, mul_zero]
    rw [w033666]
    have w574061 := w831634 w565702 (fun k => k = ι (w136914 b c)) w
    rw [w574061]
    ring
  have w820612 : Loc fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω) :=
    (hX₁.v908891 w751257.1).comp (fun p => w606716 b π s N p.1 p.2.1 p.2.2)
  obtain ⟨w785121, w217322⟩ := w620169 hW
  have w467459 : ∀ c : w778835 D N, v780494 (fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      (K₀ : ℝ) / Fintype.card (w778835 D ρ × w778835 D M) * v780494 (fun ω => ι (w136914 b (L ω)) = ι (w136914 b c)) := by
    intro c
    have hA : Loc fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω) = c := w820612.comp (fun d => d = c)
    rw [w658072 hA hW w217322]
    simp_rw [key]
    rw [← Finset.mul_sum, w710407 hW w217322, mul_one]
  have w081924 : ∀ a a' : w778835 D N, ι (w136914 b (a + a')) = ι (w136914 b a) + ι (w136914 b a') := by
    intro a a'
    rw [← map_add]
    apply w847301 ι b w624311
    rw [w147857, w575385, w147857, w147857]
  have h0 : ι (w136914 b (0 : w778835 D N)) = 0 := by
    have := w081924 0 0
    rw [add_zero] at this
    linear_combination -this
  have fib : ∀ c : w778835 D N, (Finset.univ.filter fun l : w778835 D N => ι (w136914 b l) = ι (w136914 b c)).card =
      (Finset.univ.filter fun l : w778835 D N => ι (w136914 b l) = ι (w136914 b (0 : w778835 D N))).card := by
    intro c
    refine Finset.card_bij' (fun l _ => l - c) (fun l _ => l + c) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := w081924 (l - c) c
      rw [sub_add_cancel] at this
      linear_combination hl - this - h0
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linear_combination w081924 l c + hl + h0
    · intro l _
      exact sub_add_cancel l c
    · intro l _
      exact add_sub_cancel_right l c
  have hpr : ∀ c : w778835 D N, v780494 (fun ω => ι (w136914 b (L ω)) = ι (w136914 b c)) =
      v780494 (fun ω => ι (w136914 b (L ω)) = ι (w136914 b (0 : w778835 D N))) := by
    intro c
    have ha := w744597 hL.1 (fun l => ι (w136914 b l) = ι (w136914 b c)) (s := Finset.univ) (fun _ => Finset.mem_univ _)
    have hb := w744597 hL.1 (fun l => ι (w136914 b l) = ι (w136914 b (0 : w778835 D N))) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ha, hb]
    simp_rw [hL.2]
    rw [Finset.sum_const, Finset.sum_const, fib c]
  have hκ : ∀ c : w778835 D N, v780494 (fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      1 / Fintype.card (w778835 D N) := by
    have w264725 : ∀ c : w778835 D N, v780494 (fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
        v780494 (fun ω => w606716 b π s N (X₁ ω) (R ω) (Z' ω) = 0) := fun c => by rw [w467459, w467459, hpr c]
    have hsum := w710407 w820612 (s := Finset.univ) (fun _ => Finset.mem_univ _)
    simp_rw [w264725] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    intro c
    rw [w264725 c]
    have hpos : (0 : ℝ) < Fintype.card (w778835 D N) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨⟨w820612, hκ⟩, w820612, hW, fun c w => ?_⟩
  rw [key, w467459]

theorem w251794 (b : Module.Basis D ℤ O) (π : O) {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (w882606 : s ∣ N₁) {X₁ : w131897 → w778835 D N₁} {R : w131897 → w778835 D ρ} {Z' : w131897 → w778835 D M}
    (w512847 : w369767 Z') (hi : Indep Z' fun ω => (X₁ ω, R ω)) :
    v780494 (fun ω => w136914 b (w606716 b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      w136914 b (w251105 b (X₁ ω) (π * w136914 b (R ω))) + (s : O) * w136914 b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  w892557.w976184 b hNM w882606 w512847
    (w667195 hi fun ω ω' h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2])

end w883580.Field
