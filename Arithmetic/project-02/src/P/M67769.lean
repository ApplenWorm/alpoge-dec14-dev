import P.M45104

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w494574.w570755
open w541206 (w371391)
open w742786 (v294300 w060579 w486150 w715738 shift)

private lemma w257922 {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {u : w209440 k d}
    (h : v294300 u.1 φ f = 0) (x : A →ₐ[ℂ] ℂ) : (u.F (x φ)).IsRoot (x f) := by
  have hx := congrArg x h
  simp only [v294300, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero, smul_eq_mul] at hx
  simpa [w209440.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc] using hx

private lemma w677717 {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : w209440 k d} {T : ℂ}
    (w727006 : w742786.w443776) (hA : w060579 A γ) (hk : 0 < k) (hu : w486150 φ f u)
    (hcard : k ≤ (w715738 φ T).ncard) (hinj : InjOn (fun x => x f) (w715738 φ T)) : (u.F T).Separable := by
  classical
  obtain ⟨-, -, hfin, hF⟩ := w727006 A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨w295639, w795580, -⟩ := (hF d u hu.2.2.1).2 T
  have w713276 : u.F T ≠ 0 := w295639.ne_zero
  have hs : ((hfin T).toFinset.image fun x => x f).card = (w715738 φ T).ncard := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj),
      Set.ncard_eq_toFinset_card _ (hfin T)]
  have hsub : ((hfin T).toFinset.image fun x => x f) ⊆ (u.F T).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots w713276]
    have := w257922 hu.2.2.1 x
    rwa [show x φ = T from hx] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (u.F T).roots
  have h3 := Polynomial.card_roots' (u.F T)
  have hnd : (u.F T).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact (nodup_roots_iff_of_splits w713276 (IsAlgClosed.splits _)).mp hnd

private lemma w223677 {k : ℕ} (Q : MvPolynomial (Fin k) ℂ) (p : Fin k → ℂ) :
    MvPolynomial.aeval (fun j (q : Fin k → ℂ) => q j) Q p = MvPolynomial.eval p Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

private lemma w168971 {k : ℕ} {Q : MvPolynomial (Fin k) ℂ} {p : Fin k → ℂ}
    (h : MvPolynomial.eval p Q ≠ 0) : Q ≠ 0 := by
  rintro rfl
  simp at h

theorem w992520 : w046471 := by
  intro e w887369 w423081 hsep g n k d M a' hM hk hd
  obtain ⟨hC, w167635⟩ := hM
  have w532320 : 0 < k := by omega
  have w005232 := e.w357698 g ℂ M.tow569116 hC
  have hA : w060579 M.ring g := e.w340082.1 g M.tow569116 hC
  have hmono : ∀ (j : ℕ) (b : Fin j → ℂ), 2 * g ≤ j →
      shift M.tow569116 j b ∈ M.ring ∧ w371391 j (shift M.tow569116 j b) :=
    fun j b hj => (w005232.2.2.2.1 j hj _).2 ⟨b, rfl⟩
  let f : M.ring := ⟨_, (hmono (k + 1) a' (by omega)).1⟩
  let φ : (Fin k → ℂ) → M.ring := fun a => ⟨_, (hmono k a (by omega)).1⟩
  have w618899 := e.points ℂ g M.tow569116 hC
  choose x hx using fun i => (w618899.2 (M.val i) (w167635 i)).1
  have w107972 : ∀ a (v : w490443 k d n), w996808 M a a' v → ∀ i, v.2 i = (x i (φ a), x i f) := by
    intro a v w573381 i
    rw [w573381.2 i, hx, hx]
  have w754227 : Function.Injective M.val → Function.Injective x := by
    intro hinj i j hij
    apply hinj
    funext l
    have hl := congrArg (fun χ : M.ring →ₐ[ℂ] ℂ => χ ⟨M.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) hij
    simp only [hx] at hl
    rwa [(w618899.2 _ (w167635 i)).2.1 l, (w618899.2 _ (w167635 j)).2.1 l] at hl
  let S : Subalgebra ℂ ((Fin k → ℂ) → ℂ) := (MvPolynomial.aeval fun j (q : Fin k → ℂ) => q j).range
  have hconst : ∀ c : ℂ, (fun _ : Fin k → ℂ => c) ∈ S := fun c =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.C c, by ext p; rw [w223677]; simp⟩
  have w721131 : ∀ j, (fun p : Fin k → ℂ => p j) ∈ S := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, by ext p; rw [w223677]; simp⟩
  have w724196 : ∀ h ∈ S, ∃ Q : MvPolynomial (Fin k) ℂ, ∀ p, h p = MvPolynomial.eval p Q := by
    rintro h ⟨Q, rfl⟩
    exact ⟨Q, fun p => w223677 Q p⟩
  obtain ⟨u, w217599, τ, -, -, -, hu⟩ := w887369 g n k d (Fin k → ℂ) S M.w658876 (fun _ => M) id (fun _ => a') w532320
    (by omega) hd (fun _ => ⟨⟨hC, w167635⟩, rfl⟩) (fun _ => hconst _) w721131 (fun _ => hconst _)
  let M₀ : v296206 ℂ g 0 := ⟨M.tow569116, Fin.elim0⟩
  obtain ⟨u₀, w930615, w354584, -, -, -, w407711⟩ := w887369 g 0 k d (Fin k → ℂ) S M.w658876 (fun _ => M₀) id (fun _ => a') w532320
    (by omega) hd (fun _ => ⟨⟨hC, fun i => i.elim0⟩, rfl⟩) (fun _ => hconst _) w721131 (fun _ => hconst _)
  choose w190385 w165650 using fun i => w724196 _ (τ i).2
  obtain ⟨Θ, hΘ⟩ := w724196 _ w930615.2
  by_cases hic : IsIntegrallyClosed M.ring
  swap
  · refine ⟨1, one_ne_zero, fun a v _ w573381 => ?_⟩
    have hN := (e.w173104 M.ring g k d (φ a) f v.1 hA w532320 (w573381.1 (φ a) f rfl rfl)).1
    exact ⟨fun h => absurd (hN.1 h) hic, ⟨fun h => absurd (hN.1 h.1) hic, fun h => absurd h.1 hic⟩,
      fun h => absurd h.1 hic⟩
  obtain ⟨φ₁, hφ₁, w751357⟩ := e.w621419 g k M.tow569116 hC hic hk
  obtain ⟨a₁, ha₁⟩ := (w005232.2.2.2.1 k (by omega) φ₁.1).1 ⟨φ₁.2, hφ₁⟩
  have w423507 : Θ ≠ 0 := by
    apply w168971 (p := a₁)
    rw [← hΘ]
    apply (w407711 a₁).2.1.2
    have w573381 := ((w407711 a₁).1 (u₀ a₁)).2 rfl
    exact ⟨(e.w173104 M.ring g k d φ₁ f (u₀ a₁).1 hA w532320 (w573381.1 φ₁ f ha₁ rfl)).2.2 hic w751357,
      fun i => i.elim0, fun i => i.elim0⟩
  have w926297 : ∀ a, MvPolynomial.eval a Θ ≠ 0 → (u a).1.w767388 := by
    intro a h
    have w573381 := ((hu a).1 (u a)).2 rfl
    have h0 : ((u a).1, (Fin.elim0 : Fin 0 → ℂ × ℂ)) = u₀ a := ((w407711 a).1 _).1 ⟨w573381.1, fun i => i.elim0⟩
    have h1 := (w407711 a).2.1.1 (by rw [hΘ]; exact h)
    rw [← h0] at h1
    exact h1.1
  have w135995 : ∀ i, w190385 i ≠ 0 := by
    intro i
    obtain ⟨φ₂, hφ₂, hcard, hinj⟩ := w423081 g k M.tow569116 (x i) f hC hic hk (hmono (k + 1) a' (by omega)).2
    obtain ⟨a₂, ha₂⟩ := (w005232.2.2.2.1 k (by omega) φ₂.1).1 ⟨φ₂.2, hφ₂⟩
    apply w168971 (p := a₂)
    rw [← w165650]
    apply ((hu a₂).2.2 i).2.2
    have w573381 := ((hu a₂).1 (u a₂)).2 rfl
    have hφ : φ₂ = φ a₂ := Subtype.ext ha₂
    rw [w107972 a₂ _ w573381 i, ← hφ]
    exact w677717 e.w474180 hA w532320 (w573381.1 φ₂ f ha₂ rfl) hcard hinj
  obtain ⟨B, -, hB, -⟩ := (e.w340082.2 M.ring g hA).2.2.2
  obtain ⟨Qs, w601673, hQs⟩ := (hsep g k M.tow569116 hC (by omega)).2 B (range x) hB (finite_range x)
  refine ⟨Θ * Qs * ∏ i, w190385 i,
    mul_ne_zero (mul_ne_zero w423507 w601673) (Finset.prod_ne_zero_iff.2 fun i _ => w135995 i), ?_⟩
  intro a v hQ w573381
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hQ
  obtain ⟨⟨w870383, w403273⟩, hQP⟩ := hQ
  obtain rfl := ((hu a).1 v).1 w573381
  have hN := (e.w173104 M.ring g k d (φ a) f (u a).1 hA w532320 (w573381.1 (φ a) f rfl rfl)).1
  have w838361 : ∀ i, ((u a).1.F ((u a).2 i).1).Separable := fun i =>
    ((hu a).2.2 i).2.1 (by rw [w165650]; exact hQP i (Finset.mem_univ i))
  have hfst : Function.Injective M.val → Function.Injective fun i => ((u a).2 i).1 := by
    intro hinj i j hij
    simp only [w107972 a _ w573381] at hij
    exact w754227 hinj (hQs a (φ a) w403273 rfl (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) hij)
  refine ⟨fun _ => w838361, ⟨fun h => ⟨hic, ?_⟩, fun h => ⟨hN.2 hic, ?_⟩⟩,
    fun h => ⟨w926297 a w870383, fun i => ⟨mem_univ _, w838361 i, ((hu a).2.2 i).1⟩, hfst h.2⟩⟩
  · intro i j hij
    apply h.2
    rw [w573381.2 i, w573381.2 j, hij]
  · intro i j hij
    exact hfst h.2 (congrArg Prod.fst hij)

end w439130.w705092.w494574.w570755
