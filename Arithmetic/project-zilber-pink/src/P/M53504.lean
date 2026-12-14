import P.M78966
import P.M90449

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w361283

theorem w353751 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section w065918

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem w831119 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ w713276
    have h : top β' ≠ top β := fun h => w713276 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem w415501 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : v608917 p)
    (w : Matrix σ A (v608917 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    w771942 top bot t w α = w470101 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [w771942, w470101, w831119 hinj β]
    simp
  · simp [w771942, w470101, hsep]

theorem w273340 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : v608917 p)
    (w : Matrix σ A (v608917 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    w470101 (top β) (bot β) (t' - u) (w771942 top bot u w) α = w470101 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [w771942, w470101, w831119 hinj β]
    simp [hsep]
    ring
  · simp [w771942, w470101, hsep]

theorem w318275 (β : B) (t' u : v608917 p) (w : Matrix σ A (v608917 p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    w470101 (top β) (bot β) (t' - u) (w771942 top bot u w) α = w771942 top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [w470101, w771942, h]

end w065918

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → w131897 → ZMod (p ^ n)}

theorem w620477 (hr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (v608917 p)} (hM : w012146 M) (hM' : w012146 M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a w512847 hM hs, hr.sub Z M' (Function.Embedding.subtype S) a w512847 hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

theorem w406624 [DecidableEq σ] (hr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (v608917 p)} (hM : w012146 M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : w530770 (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b w512847 hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [w075803.v376252, hxy]
  · simp [hb y hy]

theorem w341524 [DecidableEq σ] (hr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (v608917 p)} (hM : w012146 M) (hM' : w012146 M') {a e : σ × Fin n → ℝ≥0}
    (w284325 : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) :
    w530770 (ξ Z M a) (ξ Z M e) = w225675 (ξ Z M' e) ^ 2 := by
  have hsq : w225675 (ξ Z M' e) ^ 2 = w530770 (ξ Z M' e) (ξ Z M' e) := by simp [w903466.w530770]
  rw [hsq, hr.gram Z M a e w512847 hM, hr.gram Z M' e e w512847 hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [w284325 x (hxy ▸ hy)]
    · simp [w075803.v376252, hxy]
  · simp [he y hy]

end w361283

open Classical in
theorem w436206 : w361283 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c w512847 hw hinj hP
  obtain ⟨B₀, w842139, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, w012146 (w771942 top bot t w) := fun t => w682013.w530675.w698487 hinj t hw
  have w640523 : ∀ (t : v608917 p) {M : Matrix σ A (v608917 p)}, w012146 M → w012146 (w470101 (top β) (bot β) t M) :=
    fun t _ hM => w682013.w530675.w698487 (w361283.w353751 (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := w842399 (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have w284325 : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have w829438 : ∀ t, ξ Z (w771942 top bot t w) e = ξ Z (w470101 (top β) (bot β) t w) e := fun t =>
    w361283.w620477 hr w512847 S (hframe t) (w640523 t hw) (w361283.w415501 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 w842139 h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (w829438 s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra w371273
    exact ht ((hB t w371273 _ (WittVector.teichmuller_coeff_zero p t)).1.trans (w829438 _).symm)
  have w375690 : c.v201174 ≤ w202788 κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold w202788
    rw [Finset.sum_eq_single β]
    · intro β' _ w713276
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact w713276 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact w713276 (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [w075803.v296260, h1, h2]
    · simp
  have w573381 : ∀ v, w530770 (ξ Z (w771942 top bot (N v : v608917 p) w) a) (ξ Z (w771942 top bot (N v : v608917 p) w) e) ≤
      c.v748064 (w910115 (N v : ZMod p)) (ξ Z (w771942 top bot (N v : v608917 p) w) a) := by
    intro v
    set u : v608917 p := (N v : v608917 p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [w284325 x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have w167635 : w910115 (N v : ZMod p) = ((u.coeff 0 : w080701.w702044 p) : OnePoint (w080701.w702044 p)) := by
      simp only [w910115, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 w842139 h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : w225675 (ξ Z w e) ^ 2 ≤ c.v748064 (w910115 (N v : ZMod p)) (ξ Z (w771942 top bot u w) e) := by
      rw [w167635, w829438]
      exact (hB _ huB u rfl).2
    have hcst : w530770 (w904492.w628217.w220534 (w904492.w143928.v254319 (w080701.w702044 p) p) (ξ Z (w771942 top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (w904492.w628217.w784594 _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : w080701.w702044 p => (t : OnePoint (w080701.w702044 p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra w371273
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : w012146 (w470101 (top β) (bot β) (t' - u) (w771942 top bot u w)) := w640523 _ (hframe u)
        have h1 := w361283.w620477 hr w512847 (fun α => ¬ S α) hw' (hframe u)
          (w361283.w318275 β t' u w) hr0
        have h2 := w361283.w620477 hr w512847 S hw' (w640523 t' hw)
          (w361283.w273340 hinj β t' u w) he0
        beta_reduce
        rw [w904492.w628217.w714518, (hB t w371273 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (w361283.w406624 hr w512847 S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (w771942 top bot u w) a = ξ Z (w771942 top bot u w) e ⊞₂ ξ Z (w771942 top bot u w) r := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r w512847 (hframe u)
    have w046396 := w904492.w628217.w935685 c (w910115 (N v : ZMod p)) (ξ Z (w771942 top bot u w) e) (ξ Z (w771942 top bot u w) r)
    rw [hcst, ← hza] at w046396
    rw [w361283.w341524 hr w512847 S (hframe u) hw w284325 he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => w573381 v
  linarith

end w439130.w906888.w565755.w569116
