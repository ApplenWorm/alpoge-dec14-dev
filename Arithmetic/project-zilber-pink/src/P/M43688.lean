module
public import P.M37773
public import P.M60849
public import P.M43750

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : w566519} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem _root_.w883580.Field.v690086.v887503.w018420 (C : v887503 g n R τ₀ τ₁ ϑ) (r : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    w849085 n (C.S r τ').w321324 :=
  (C.S r τ').w984150 fun i => C.w079639 r τ' i

theorem _root_.w883580.Field.v690086.v887503.w391928 (C : v887503 g n R τ₀ τ₁ ϑ) (τ' : L ≃ₐ[ℚ] L) :
    (C.S 0 τ').w321324 = 0 := by
  funext m μ
  unfold v088177.w321324
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.w559472 τ' i, if_neg (by omega)]

section w851305
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

def v558972 (r : ℕ) (hr : r < G.n) (j : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < G.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨G.n - r - 1, by omega⟩)

theorem w979774 {r : ℕ} (hr : r < G.n) {j : ℕ} (hj : j ≤ G.n) : G.w023968 r (G.v558972 r hr j) = j := by
  unfold v558972
  split_ifs with h1 h2 h3 <;> simp [w023968] <;> omega

theorem w390150 (C : v887503 g n G.n τ₀ τ₁ ϑ) {r : ℕ} (hr : r < G.n) (j : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    G.w504901 C r (G.v558972 r hr j, τ') = (C.S (G.n - j) τ').w321324 := by
  unfold w504901
  by_cases hj : j ≤ G.n
  · rw [G.w979774 hr hj]
  · have h : G.w023968 r (G.v558972 r hr j) = G.n := by
      unfold v558972
      split_ifs with h1 h2 h3 <;> simp [w023968] <;> omega
    rw [h, Nat.sub_self, show G.n - j = 0 by omega]

theorem w957760 {r : ℕ} (hr : r < G.n) {i j : ℕ} (hi : i ≤ G.n) (hj : j ≤ G.n) (h : G.v558972 r hr i = G.v558972 r hr j) :
    i = j := by
  rw [← G.w979774 hr hi, ← G.w979774 hr hj, h]

theorem w504140 {r : ℕ} (hr : r < G.n) (α : Option (Fin r ⊕ Fin (G.n - r))) (hα : G.w023968 r α < G.n) :
    G.v558972 r hr (G.w023968 r α) = α := by
  rcases α with _ | a | b
  · simp [w023968, v558972]
  · have := a.2
    simp [w023968, v558972, a.2]
  · have := b.2
    simp only [w023968] at hα ⊢
    unfold v558972
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem w522353 {k : ℕ} (hk : k < G.n) : w369767 (G.X k) := by
  have h1 := w063112.w812984 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω))) G.w405995
  exact (w834876.1 h1).1 ⟨k, hk⟩

end w851305

theorem w879170 {w : w883580.Field.v690086.w178017 L} {ω : v052466} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {m : ℕ}
    {a a' : ℕ → ℝ → ℝ≥0} {R' B e τ ε : ℝ} (h : a = a') (J : w.w223076 ω β q m a R' B e τ ε) :
    (cast (congrArg (fun a'' => w.w223076 ω β q m a'' R' B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem w947066 (w : w883580.Field.v690086.w178017 L) {sc : w816080} (G : w865716 (w.v072991 1) w.w809109) (C : v887503 g sc.n G.n τ₀ τ₁ ϑ)
    {r : ℕ} (hr : r < G.n) (hn : G.n ≤ sc.n + 1)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (lb : ι → L ≃ₐ[ℚ] L) (hcd : ∀ i ∈ s, cd i < G.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → lb i = lb j → i = j)
    (hcov : ∀ j < G.n, ∀ τ' : L ≃ₐ[ℚ] L, ∃ i ∈ s, cd i = j ∧ lb i = τ')
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.w223076 sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).w321324 G₀ G₀ e₀ sc.τ ε₀)
    (hc : w.w809109 ≤ sc.T) (hω : w.w231743 sc.ω)
    (Z : ∀ i, w131897 → w778835 w.D (q i)) (w512847 : ∀ i ∈ s, w369767 (Z i)) (V : Option (Fin r ⊕ Fin (G.n - r)) → w131897 → 𝓞 L)
    (hV : ∀ i ∈ s, V (G.v558972 r hr (cd i)) = w.w623945 1 (Z i)) (he₀ : 0 < e₀)
    (hε : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10)
    (he : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (w249829 : Real.log (G₀ / e₀) ≤ sc.T) (hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.w809109 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.w937997 sc (G.w504901 C r) V (w381257 s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega) 1
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (w512847 i₀ hi₀))
  have w779677 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.v072991 1)]
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    have h0 : s.card ≤ (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card :=
      Finset.card_le_card_of_injOn (fun i => (cd i, lb i))
        (fun i hi => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (hcd i hi), Finset.mem_univ _⟩))
        fun i hi j hj h => hinj i hi j hj (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, w779677] at h0
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hs1 : 1 ≤ s.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  let e : ι → Option (Fin r ⊕ Fin (G.n - r)) × (L ≃ₐ[ℚ] L) := fun i => (G.v558972 r hr (cd i), lb i)
  have w681963 : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj h =>
    hinj i hi j hj (G.w957760 hr (hcd i hi).le (hcd j hj).le (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → G.w504901 C r α = 0 := by
    intro α hα
    by_cases h : G.w023968 r α.1 < G.n
    · obtain ⟨i, hi, hci, hli⟩ := hcov _ h α.2
      exact absurd (Prod.ext (by simp only [e]; rw [hci, G.w504140 hr α.1 h]) hli) (hα i hi)
    · show (C.S (G.n - G.w023968 r α.1) α.2).w321324 = 0
      rw [show G.n - G.w023968 r α.1 = 0 by omega]
      exact C.w391928 _
  have ha : ∀ α, w849085 sc.n (G.w504901 C r α) := fun α => C.w018420 _ _
  let J' : ∀ i, w.w223076 sc.ω (e i).2 (q i) sc.n (G.w504901 C r (e i)) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun a'' => w.w223076 sc.ω (lb i) (q i) sc.n a'' G₀ G₀ e₀ sc.τ ε₀)
      (G.w390150 C hr (cd i) (lb i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => w879170 (G.w390150 C hr (cd i) (lb i)).symm (J i)
  have key := w.w789799 (sc := sc) s hcard (by nlinarith) e w681963 (G.w504901 C r) ha0 ha J' hω hε₀ Z w512847 V
    hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ w249829 (by push_cast; linarith)
    (by push_cast; linarith)
  simpa only [hY] using key

end w883580.Field.w865716
