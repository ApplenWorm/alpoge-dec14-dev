module
public import P.M26867
public import P.M50889

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

private theorem v088177.w984150 {g : w566519} (S : v088177 g) {n : ℕ} (hf : ∀ i, S.f i ≤ n) : w849085 n S.w321324 := by
  refine ⟨fun m => ?_, ⟨g.K, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold v088177.w321324
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioc).const_mul _
    · exact measurable_const
  · unfold v088177.w321324
    calc _ ≤ ∑ _i ∈ Finset.range g.K, (1 : ℝ≥0) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · calc S.φ i * (g.w158275 i).indicator 1 μ ≤ 1 * 1 :=
                mul_le_mul' (S.w438614 i) (Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
              _ = 1 := one_mul 1
          · exact zero_le_one
      _ = g.K := by simp
  · unfold v088177.w321324
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : m + 1 < S.f i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · funext μ
    unfold v088177.w321324
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [if_neg (by omega)]

variable {g : w566519} {Lp : ℕ}

theorem v298554.w303357 (t : v298554 g Lp) {r n : ℕ} (hr : r ≤ n) : w849085 n (t.trunc r).w321324 :=
  (t.trunc r).w984150 fun i => (t.w440580 r i).trans hr

theorem v298554.w848062 (t : v298554 g Lp) : (t.trunc 0).w321324 = 0 := by
  funext m μ
  unfold v088177.w321324
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t.w108328 i, if_neg (by omega)]

namespace w169977
variable (L : w169977)

def v558972 (r : ℕ) (hr : r < L.n) (j : ℕ) : Option (Fin r ⊕ Fin (L.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < L.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨L.n - r - 1, by omega⟩)

theorem w979774 {r : ℕ} (hr : r < L.n) {j : ℕ} (hj : j ≤ L.n) : L.w023968 r (L.v558972 r hr j) = j := by
  unfold v558972
  split_ifs with h1 h2 h3 <;> simp [w023968] <;> omega

theorem w390150 (t : v298554 g Lp) {r : ℕ} (hr : r < L.n) (j : ℕ) :
    L.w504901 t r (L.v558972 r hr j) = (t.trunc (L.n - j)).w321324 := by
  unfold w504901
  by_cases hj : j ≤ L.n
  · rw [L.w979774 hr hj]
  · have h : L.w023968 r (L.v558972 r hr j) = L.n := by
      unfold v558972
      split_ifs with h1 h2 h3 <;> simp [w023968] <;> omega
    rw [h, Nat.sub_self, show L.n - j = 0 by omega]

theorem w957760 {r : ℕ} (hr : r < L.n) {i j : ℕ} (hi : i ≤ L.n) (hj : j ≤ L.n) (h : L.v558972 r hr i = L.v558972 r hr j) :
    i = j := by
  rw [← L.w979774 hr hi, ← L.w979774 hr hj, h]

theorem w504140 {r : ℕ} (hr : r < L.n) (α : Option (Fin r ⊕ Fin (L.n - r))) (hα : L.w023968 r α < L.n) :
    L.v558972 r hr (L.w023968 r α) = α := by
  rcases α with _ | a | b
  · simp [w023968, v558972]
  · have := a.2
    simp [w023968, v558972, a.2]
  · have := b.2
    simp only [w023968] at hα ⊢
    unfold v558972
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem w879170 {w : w178017} {ω : v052466} {q : ℕ} [NeZero q] {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.w223076 ω q n a R B e τ ε) :
    (cast (congrArg (fun b => w.w223076 ω q n b R B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem w947066 (w : w178017) {sc : w816080} (t : v298554 g Lp) {r : ℕ} (hr : r < L.n) (hn : L.n ≤ sc.n)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (hcd : ∀ i ∈ s, cd i < L.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → i = j) (hcov : ∀ j < L.n, ∃ i ∈ s, cd i = j)
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.w223076 sc.ω (q i) sc.n (t.trunc (L.n - cd i)).w321324 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ i, w131897 → ZMod (q i)) (w512847 : ∀ i ∈ s, w369767 (Z i)) (V : Option (Fin r ⊕ Fin (L.n - r)) → w131897 → ℤ)
    (hV : ∀ i ∈ s, V (L.v558972 r hr (cd i)) = w136914 (Z i)) (he₀ : 0 < e₀)
    (hε : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10) (he : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (w249829 : Real.log (G₀ / e₀) ≤ sc.T) (hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.w937997 sc (L.w504901 t r) V (w381257 s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega)
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (w512847 i₀ hi₀))
  let J' : ∀ i, w.w223076 sc.ω (q i) sc.n (L.w504901 t r (L.v558972 r hr (cd i))) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun b => w.w223076 sc.ω (q i) sc.n b G₀ G₀ e₀ sc.τ ε₀) (L.w390150 t hr (cd i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => w879170 (L.w390150 t hr (cd i)).symm (J i)
  have hcard : s.card ≤ L.n + 1 := by
    have : s.card ≤ (Finset.range L.n).card :=
      Finset.card_le_card_of_injOn cd (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hcd i hi)))
        fun i hi j hj h => hinj i hi j hj h
    rw [Finset.card_range] at this
    omega
  have w376249 : ∀ i ∈ s, ∀ j ∈ s, L.v558972 r hr (cd i) = L.v558972 r hr (cd j) → i = j := fun i hi j hj h =>
    hinj i hi j hj (L.w957760 hr (hcd i hi).le (hcd j hj).le h)
  have ha0 : ∀ α, (∀ i ∈ s, L.v558972 r hr (cd i) ≠ α) → L.w504901 t r α = 0 := by
    intro α hα
    by_cases h : L.w023968 r α < L.n
    · obtain ⟨i, hi, hci⟩ := hcov _ h
      exact absurd (by rw [hci, L.w504140 hr α h]) (hα i hi)
    · unfold w504901
      rw [show L.n - L.w023968 r α = 0 by omega]
      exact t.w848062
  have ha : ∀ α, w849085 sc.n (L.w504901 t r α) := fun α =>
    t.w303357 ((Nat.sub_le _ _).trans hn)
  have key := w.w789799 (sc := sc) s hcard (by omega) (fun i => L.v558972 r hr (cd i)) w376249
    (L.w504901 t r) ha0 ha J' hε₀ Z w512847 V hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ w249829
    (by push_cast; linarith) (by push_cast; linarith)
  simpa only [hY] using key

theorem w522353 {k : ℕ} (hk : k < L.n) : w369767 (L.X k) := by
  have h1 := w063112.w812984 (E := fun ω (k : Fin L.n) => L.X k ω)
    (E' := fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.w007812 j ω, L.w065886 j ω))) L.w405995
  exact (w834876.1 h1).1 ⟨k, hk⟩

end w169977
end w883580
