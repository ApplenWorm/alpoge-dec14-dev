import P.M04379

noncomputable section
namespace w439130.v274497
open MvPolynomial w439130.V w439130.V.w618655
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)
open Fintype (card)

private def w681076 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w957814 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    w681076 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem w379076 {σ : Type} (P Q : MvPolynomial σ ℤ) : w681076 (P + Q) ≤
    w681076 P + w681076 Q := by
  classical
  rw [w957814 (P + Q) _ support_add, w957814 P (P.support ∪ Q.support)
    Finset.subset_union_left, w957814 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w117407 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w681076 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w681076 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w681076]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w379076 _ _).trans (Nat.add_le_add_left ih _)

private theorem w608056 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : w681076 (monomial m c) =
    c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w681076]
  · simp [w681076, support_monomial, hc]

private theorem w556769 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) :
    w681076 (rename e P) ≤ w681076 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w117407 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, w608056]

private theorem w585398 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub
      (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

private theorem w871417 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    w681076 (pderiv i P) ≤ P.totalDegree * w681076 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w117407 _ _).trans ?_
  rw [w681076, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, w608056, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem w586498 {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b')
    (hP : v992012 b P) :
    v992012 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w903527 {σ τ : Type} {b : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ}
    (h : v992012 b P) :
    v992012 b (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (w556769 e P).trans h.2⟩

private theorem w533231 {σ : Type} {b D : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 b P)
    (hD : P.totalDegree ≤ D) (ℓ : List σ) :
    (ℓ.foldr (fun i Q => pderiv i Q) P).totalDegree ≤ D ∧
      v992012 (b + ℓ.length * D) (ℓ.foldr (fun i Q => pderiv i Q) P) := by
  induction ℓ with
  | nil => exact ⟨hD, by simpa using hP⟩
  | cons i ℓ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨(w585398 _ i).trans h1, (w585398 _ i).trans (h2.trans ?_),
      (w871417 _ i).trans ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
    · calc _ ≤ 2 ^ D * 2 ^ (b + ℓ.length * D) := Nat.mul_le_mul (h1.trans Nat.lt_two_pow_self.le) h3
        _ = 2 ^ (b + (ℓ.length + 1) * D) := by rw [← pow_add]; congr 1; ring

private def v495401 {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def w762893 (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (v495401 E) 1)

private theorem w830279 {K : Type} [CommRing K] {s g : ℕ} (P : MvPolynomial (Fin s) K)
    (hP : P.totalDegree ≤ g) : ∑ E : Fin s → Fin (g + 1),
        monomial (v495401 E) (P.coeff (v495401 E)) = P := by
  classical
  have hinj : Function.Injective (v495401 (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [v495401] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [v495401]⟩
  · simp [notMem_support_iff.1 hd]

private theorem w374317 {K γ σ : Type} [CommRing K] {s g : ℕ} (c : γ → K)
    (e : Fin s → σ)
    (P : MvPolynomial (Fin s) K) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (v495401 E)) (w762893 γ e g) = rename e P := by
  conv_rhs => rw [← w830279 P hP]
  simp only [subst, w762893, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl,
      Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem w536876 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (w762893 γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans
      ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (v495401 E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [v495401] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem w591614 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    v992012 ((g + 1) ^ s + (s * g + 1)) (w762893 γ e g) := by
  refine ⟨(w536876 e).trans (Nat.le_add_left _ _), ?_⟩
  have h : w681076 (w762893 γ e g) ≤ (g + 1) ^ s :=
    calc _ ≤ ∑ w998653 : Fin s → Fin (g + 1), 1 :=
          (w117407 _ _).trans (Finset.sum_le_sum fun E _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul, w608056]; simp)
      _ = (g + 1) ^ s := by simp
  exact h.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))

private theorem w958822 {α β F : Type} [CommRing F] (c : α → F) (i : β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (pderiv (Sum.inr i) P) = pderiv i (subst c P) := by
  classical
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem w750083 {α β F : Type} [CommRing F] (c : α → F) (ℓ : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
        ℓ.foldr (fun i Q => pderiv i Q) (subst c P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons]; rw [w958822, ih]

private theorem w710565 {α β R : Type} [CommRing R] {f : α → β}
    (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (ℓ.foldr (fun i Q => pderiv i Q) P) =
        (ℓ.map f).foldr (fun i Q => pderiv i Q) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, List.map_cons]; rw [← ih, pderiv_rename hf]

private theorem w664252 {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) =
        subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem w169921 {g s d : ℕ} (hs : 1 ≤ s) (w361782 : s ≤ d) :
    g + (g + 1) ^ s ≤ (g + 2) ^ (d + 3) ∧ (g + 1) ^ s + (s * g + 1) * (g + 1) ≤
        (g + 2) ^ (d + 3) := by
  set m := g + 2 with hm
  have w304552 : 2 ≤ m := by omega
  have hM : m ^ (d + 3) = m ^ (d + 2) * m := pow_succ _ _
  have h1 : (g + 1) ^ s ≤ m ^ (d + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have w387345 : s ≤ m ^ s := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w304552 s)
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ (d + 2) :=
    calc (s * g + 1) * (g + 1) ≤ (s * m) * m := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ (m ^ s * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w387345)
      _ = m ^ (s + 2) := by ring
      _ ≤ m ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : g ≤ m ^ (d + 2) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  have h4 : 2 * m ^ (d + 2) ≤ m ^ (d + 3) := by rw [hM, mul_comm]; exact Nat.mul_le_mul_left _ w304552
  constructor <;> omega

private theorem w467624 {k : Type} [Field k] [NumberField k] (x : k) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

theorem w310451 : w789465 := by
  intro cut k _ _ d g 𝓛 c a h hS w403735 w831082
  classical
  obtain ⟨H, w152520, w403624, w620876, w387121⟩ := w831082
  set T := Finset.univ.map 𝓛.e with hT
  let toT : Fin 𝓛.s → T := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have w246284 : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, w469651⟩ := cut (Fin d) k k T (fun i => subst c (𝓛.R i)) a (rename toT H) w403735
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => w152520 (rename_injective _ w246284 (by rw [h', map_zero])))
    (by rw [aeval_rename]; rw [← coe_aeval_eq_eval] at w387121; exact w387121)
  obtain ⟨j₀, -, w095346⟩ := Finset.mem_map.1 j.2
  rw [← w095346] at w469651
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans w403624)
  have hs1 : 1 ≤ 𝓛.s := Fin.pos j₀
  have w361782 : 𝓛.s ≤ d := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  obtain ⟨w450802, w587563⟩ := w169921 (g := g) hs1 w361782
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun m => (J.equivFin.symm m : Fin 𝓛.s)
  have w219502 : Function.Injective index :=
      fun m m' hm => J.equivFin.symm.injective (Subtype.ext hm)
  have w713276 : ∀ m, index m ≠ j₀ := fun m => (Finset.mem_erase.1 (J.equivFin.symm m).2).1
  have hcover : ∀ m, m ≠ j₀ → ∃ m', index m' = m := fun m hm =>
    ⟨J.equivFin ⟨m, Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → k := Sum.elim c fun E => H.coeff (v495401 E)
  let D := (ℓ.map Subtype.val).foldr (fun i P => pderiv (Sum.inr i) P) (w762893 𝓛.γ 𝓛.e g)
  let w172253 : V.v817492.v963597 (Fin d) 0 :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := fun _ => 0
      s := J.card
      e := ⟨fun m => 𝓛.e (index m), 𝓛.e.injective.comp w219502⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => i.elim0 }
  have w428092 : Finset.univ.map w172253.e = T.erase (𝓛.e j₀) := by
    ext y
    simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun h' => w713276 m (𝓛.e.injective h'), index m, rfl⟩
    · rintro ⟨hy, m, rfl⟩
      obtain ⟨m', hm'⟩ := hcover m fun h' => hy (h' ▸ rfl)
      exact ⟨m', show 𝓛.e (index m') = 𝓛.e m by rw [hm']⟩
  have hR : (fun i => subst c' (w172253.R i)) = Function.update (fun i => subst c (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
          (𝓛.e j₀)) = _
      rw [Function.update_self, w750083, w374317 c 𝓛.e H w403624,
        w710565 Subtype.val_injective, rename_rename]
      rfl
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i))
          (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, w664252]
  have w468319 : w960950 w172253 c' a := by
    show w991101 (Finset.univ.map w172253.e) (fun i => subst c' (w172253.R i)) a
    rw [w428092, hR]
    exact w469651
  have h0 : 0 ≤ h := (w467624 _).trans (w620876 0)
  refine ⟨w172253, c', ⟨?_, fun i => ?_, fun i => i.elim0⟩, w468319, ?_, ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ _
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right hS.1 _).trans w450802
  · show v992012 _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      have hD := (w533231 (w591614 (γ := 𝓛.γ) (g := g) 𝓛.e)
        (w536876 𝓛.e) ((ℓ.map Subtype.val).map Sum.inr)).2
      rw [List.foldr_map] at hD
      refine w586498 ?_ hD
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + ℓ.length * (𝓛.s * g + 1) ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact w586498 ((by omega : g ≤ g + (g + 1) ^ 𝓛.s).trans w450802)
          (w903527 _ (hS.2.1 i))
  · show J.card + 1 = 𝓛.s
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [v319926, v319926, Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (v495401 E)) ≤ ((g + 1 : ℝ)) ^ 𝓛.s * h := by
      refine (Finset.sum_le_sum fun E _ => w620876 _).trans ?_
      simp
    have h2 : ((g + 1 : ℝ)) ^ 𝓛.s * h ≤ ((g : ℝ) + 1) ^ d * h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀
          (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) w361782) h0
    linarith

end w439130.v274497
