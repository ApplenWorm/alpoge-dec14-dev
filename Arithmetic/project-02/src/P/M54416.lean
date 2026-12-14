import P.M22669
noncomputable section
namespace w439130.w618655
namespace w124223
open MvPolynomial w902588
open scoped Classical

theorem w771888 (w513159 : w300994) {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, w668302 ℂ (f i) ≤ c) : w668302 ℂ (∑ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (w513159 ℂ K).const 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ((w513159 ℂ K).add _ _).trans (by linarith [h j])

theorem w284918 (w513159 : w300994) {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, w668302 ℂ (f i) ≤ c) : w668302 ℂ (∏ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (w513159 ℂ K).const 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    exact ((w513159 ℂ K).mul _ _).trans (by linarith [h j])

theorem w183441 {ι K : Type} (S f : Finset ι → K) (op : K → K → K) (g : ι → K) (h0 : f ∅ = S ∅)
    (hS : ∀ s j, j ∉ s → S (insert j s) = op (S s) (g j)) (hf : ∀ s j, j ∉ s → f (insert j s) = op (f s) (g j)) :
    f = S := by
  funext s
  induction s using Finset.induction_on with
  | empty => exact h0
  | insert j s hj ih => rw [hf _ _ hj, ih, hS _ _ hj]

section
variable (hD : w081967) (hT : w285275) (hK : w505023)
variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303}
include hD hT hK

omit hT in
theorem v714059 (hC : w628217 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (w513829 : w133511 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : w765830 Γ C J φ) (S : ∀ π x, Finset (J π) → (C π x).K) (op : ∀ π x, (C π x).K → (C π x).K → (C π x).K)
    (w825371 : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) a b, w490344 Γ' (ρ.v539520 C) a → w490344 Γ' (ρ.v539520 C) b →
      w490344 Γ' (ρ.v539520 C) fun π x => op (ρ.par π) (ρ.pt x) (a π x) (b π x))
    (hu : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ), w490344 Γ' (ρ.v539520 C) fun π x => S (ρ.par π) (ρ.pt x) ∅)
    (hs : ∀ π x s j, j ∉ s → S π x (insert j s) = op π x (S π x s) (φ π x j))
    {e : Γ.P → ℕ} (w654577 : w733139 e) (hb : ∀ π x s, w668302 ℂ (S π x s) ≤ e π) :
    w490344 Γ C fun π x => S π x Finset.univ := by
  refine hK.graph hC w654577 (fun π x => hb π x _) fun Γ' ρ ψ hψ => ?_
  refine v282432.congr (hK.ex (W := fun π => Finset (J (ρ.par π)))
    (R := fun π x f => f ∅ = S (ρ.par π) (ρ.pt x) ∅ ∧ (∀ sj : Finset (J (ρ.par π)) × J (ρ.par π), sj.2 ∉ sj.1 →
      f (insert sj.2 sj.1) = op (ρ.par π) (ρ.pt x) (f sj.1) (φ (ρ.par π) (ρ.pt x) sj.2)) ∧ ψ π x = f Finset.univ)
    (fun π => e (ρ.par π)) (hC.pull ρ) (w654577.comp ρ.w050328) (fun π x f hf => ⟨f, fun s => ?_, hf⟩)
      fun Γ'' ρ' f hf => ?_)
    fun π x => ⟨fun h => ⟨S (ρ.par π) (ρ.pt x), rfl, fun sj hj => hs _ _ _ _ hj, h⟩, fun ⟨f, h0, h1, h2⟩ => ?_⟩
  · rw [w183441 (S (ρ.par π) (ρ.pt x)) f _ _ hf.1 (fun s j hj => hs _ _ s j hj) fun s j hj => hf.2.1 (s, j) hj]
    exact hb _ _ s
  · have A : v282432 Γ'' fun π x => f π x ∅ = S (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) ∅ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (w765830.v601682 hf (Hom.v419109 Γ'') fun _ => ∅) (hu Γ'' (ρ'.trans ρ))
    have B : v282432 Γ'' fun π x => ∀ sj : Finset (J (ρ.par (ρ'.par π))) × J (ρ.par (ρ'.par π)), sj.2 ∉ sj.1 →
        f π x (insert sj.2 sj.1) = op (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) (f π x sj.1)
          (φ (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) sj.2) :=
      hD.w342952 (w133511.v227210 (w133511.v735358 (w513829.comp (ρ'.trans ρ).w050328)) (w513829.comp (ρ'.trans ρ).w050328)) fun w845002 w099963 sj =>
        v282432.congr (hD.imp (hD.pure (Γ := w845002) fun π => (sj π).2 ∉ (sj π).1)
          (hK.eq (hC.pull (w099963.trans (ρ'.trans ρ))) (w765830.v601682 hf w099963 fun π => insert (sj π).2 (sj π).1)
            (w825371 w845002 (w099963.trans (ρ'.trans ρ)) _ _ (w765830.v601682 hf w099963 fun π => (sj π).1)
              (w765830.v601682 hφ (w099963.trans (ρ'.trans ρ)) fun π => (sj π).2)))) fun _ _ => Iff.rfl
    have w189078 : v282432 Γ'' fun π x => ψ (ρ'.par π) (ρ'.pt x) = f π x Finset.univ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (hψ.pull ρ') (w765830.v601682 hf (Hom.v419109 Γ'') fun _ => Finset.univ)
    exact v282432.congr (hD.and A (hD.and B w189078)) fun _ _ => Iff.rfl
  · rw [h2, w183441 (S (ρ.par π) (ρ.pt x)) f _ _ h0 (fun s j hj => hs _ _ s j hj) fun s j hj => h1 (s, j) hj]

theorem w100765 (w513159 : w300994) (hC : w628217 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (w513829 : w133511 J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : w765830 Γ C J φ) : w490344 Γ C fun π x => ∑ j, φ π x j := by
  obtain ⟨c, w525304, hc⟩ := hφ.1
  obtain ⟨c', w956788, hc'⟩ := w525304.v656763
  exact v714059 hD hK hC w513829 hφ (fun π x s => ∑ j ∈ s, φ π x j) (fun _ _ a b => a + b)
    (fun _ ρ _ _ ha hb => hK.add (hC.pull ρ) ha hb)
    (fun _ ρ => w490344.congr (w561194 hT hK (hC.pull ρ)) fun _ _ => Finset.sum_empty)
    (fun π x s j hj => by rw [Finset.sum_insert hj, add_comm]) (w513829.2.mul w956788) fun π x s =>
      (w771888 w513159 s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem w429993 (w513159 : w300994) (hC : w628217 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (w513829 : w133511 J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : w765830 Γ C J φ) : w490344 Γ C fun π x => ∏ j, φ π x j := by
  obtain ⟨c, w525304, hc⟩ := hφ.1
  obtain ⟨c', w956788, hc'⟩ := w525304.v656763
  exact v714059 hD hK hC w513829 hφ (fun π x s => ∏ j ∈ s, φ π x j) (fun _ _ a b => a * b)
    (fun _ ρ _ _ ha hb => hK.mul (hC.pull ρ) ha hb)
    (fun _ ρ => w490344.congr (w455338 hT hK (hC.pull ρ)) fun _ _ => Finset.prod_empty)
    (fun π x s j hj => by rw [Finset.prod_insert hj, mul_comm]) (w513829.2.mul w956788) fun π x s =>
      (w284918 w513159 s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem w066331 (w513159 : w300994) (hC : w628217 Γ C) {φ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) {n : Γ.P → ℕ}
    (w482155 : w733139 n) : w490344 Γ C fun π x => φ π x ^ n π :=
  w490344.congr (w429993 hD hT hK w513159 hC (w133511.fin w482155) (φ := fun π x _ => φ π x) (w765830.intro fun _ ρ _ => hφ.pull ρ))
    fun _ _ => (Fin.prod_const _ _).symm

theorem w232196 (w513159 : w300994) (hC : w628217 Γ C) {φ : ∀ π x, (C π x).K} (hφ : w490344 Γ C φ) {n : Γ.P → ℤ}
    (w482155 : w733139 n) : w490344 Γ C fun π x => φ π x ^ n π :=
  w490344.congr (hK.mul hC (w066331 hD hT hK w513159 hC hφ (w482155.v813651.v558824 fun π => by omega))
    (hK.inv hC (w066331 hD hT hK w513159 hC hφ (w482155.v813651.v558824 fun π => by omega)))) fun _ _ => w524381 _ _

theorem w522107 (w513159 : w300994) (hC : w628217 Γ C) {φ ψ : ∀ π x, (C π x).K} {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    {D : Γ.P → ℕ} (w757562 : w733139 D) (hφ : w490344 Γ C φ) (hψ : w490344 Γ C ψ) (hy : w431947 Γ (fun _ => ℕ × ℕ) y) :
    w490344 Γ C fun π x => aeval ![φ π x, ψ π x] (w455305 (D π) (y π x)) := by
  have w513829 : w133511 fun π => Fin (D π + 1) × Fin (D π + 1) :=
    (w133511.fin (w757562.add (w733139.const 1))).v227210 (w133511.fin (w757562.add (w733139.const 1)))
  refine w490344.congr (w100765 hD hT hK w513159 hC w513829 (φ := fun π x j => algebraMap ℂ _ (y π x ((j.1 : ℕ), (j.2 : ℕ))) *
    φ π x ^ (j.1 : ℕ) * ψ π x ^ (j.2 : ℕ)) (w765830.intro fun Γ' ρ j => ?_)) fun π x => ?_
  · have t1 : w733139 fun π => ((j π).1 : ℕ) := (w757562.comp ρ.w050328).v558824 fun π => Nat.lt_succ_iff.mp (j π).1.isLt
    have t2 : w733139 fun π => ((j π).2 : ℕ) := (w757562.comp ρ.w050328).v558824 fun π => Nat.lt_succ_iff.mp (j π).2.isLt
    exact hK.mul (hC.pull ρ) (hK.mul (hC.pull ρ) (hK.const (hC.pull ρ)
      (w431947.v601682 hy ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ)))) (w066331 hD hT hK w513159 (hC.pull ρ) (hφ.pull ρ) t1))
        (w066331 hD hT hK w513159 (hC.pull ρ) (hψ.pull ρ) t2)
  · simp only [w455305, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]

end
end w124223
end w439130.w618655

