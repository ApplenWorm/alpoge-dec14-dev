import P.M71333
import P.M12659

noncomputable section
namespace w439130.v819083
open w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073
open MvPolynomial NumberField w351061 Height w439130.V.w618655 w439130.V.w618655.w639649
open w439130.V.w214750.v126221 (subst)
open Fintype (card)
open w439130.v274497 (w588642 w718181 v319926)
variable {F : Type} [Field F]

private def v495401 {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def w918557 (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (v495401 E) 1)

private theorem w830279 {s g : ℕ} (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    ∑ E : Fin s → Fin (g + 1), monomial (v495401 E) (P.coeff (v495401 E)) = P := by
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

private theorem w111150 {γ σ : Type} {s g : ℕ} (c : γ → F) (e : Fin s → σ)
    (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (v495401 E)) (w918557 γ e g) = rename e P := by
  conv_rhs => rw [← w830279 P hP]
  simp only [subst, w918557, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem w269340 {α β R : Type} [CommRing R] {f : α → β} (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (w189505 ℓ P) = w189505 (ℓ.map f) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [w718235, List.map_cons, w718235, ← ih, pderiv_rename hf]

private theorem w898192 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (w918557 γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (v495401 E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [v495401] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem w837957 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    w681076 (w918557 γ e g) ≤ (g + 1) ^ s := by
  calc _ ≤ ∑ w998653 : Fin s → Fin (g + 1), 1 :=
        (w117407 _ _).trans (Finset.sum_le_sum fun E _ => by
          rw [rename_monomial, X, monomial_mul_monomial, one_mul, w782054])
    _ = (g + 1) ^ s := by simp

private theorem w174109 {a : ℕ} {G G' : ℕ → ℕ} (hG : v155653 a G G') (g : ℕ) : w522146 a g ≤ G' g := by
  have w547274 : ∀ b, b ≤ G b := fun b =>
    ((by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)).trans (hG.1.2 b)
  have w571671 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => by rw [Function.iterate_succ_apply]; exact (w547274 b).trans (ih _)
  calc w522146 a g ≤ G g := hG.1.2 g
    _ ≤ G^[8] (G g) := w571671 8 _
    _ = G^[9] g := (Function.iterate_succ_apply G 8 g).symm
    _ ≤ G' g := hG.2 g

private theorem w925281 {a g s : ℕ} (hs : s ≤ a) :
    g + (g + 1) ^ s + (s * g + 1) * (g + 1) ≤ w522146 a g := by
  show _ ≤ (a + g + 2) ^ (a + 10) ^ 2
  set m := a + g + 2 with hm
  have h1 : (g + 1) ^ s ≤ m ^ (a + 3) :=
    ((Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) hs)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ 3 := by
    have h : s * g + 1 ≤ m * m := by nlinarith
    calc (s * g + 1) * (g + 1) ≤ (m * m) * m := Nat.mul_le_mul h (by omega)
      _ = m ^ 3 := by ring
  have h3 : m ^ 3 ≤ m ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : g ≤ m ^ (a + 3) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  calc _ ≤ 4 * m ^ (a + 3) := by omega
    _ ≤ m ^ 2 * m ^ (a + 3) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = m ^ (a + 5) := by ring
    _ ≤ m ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

private theorem w467624 [NumberField F] (q : F) : 0 ≤ ht q :=
  div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)

private theorem w800543 {γ δ ι S : Type} [CommRing S] (c : γ → S) (d : δ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : w021680 (Sum.elim c d) x (rename (Sum.map Sum.inl id) P) = w021680 c x P := by
  simp only [w021680, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext k
  rcases k with k | k <;> rfl

private theorem w664252 {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) = subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem w801105 {γ δ ι : Type} (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (Sum.inr l) (rename (Sum.map (Sum.inl : γ → γ ⊕ δ) id) P) =
      rename (Sum.map Sum.inl id) (pderiv (Sum.inr l) P) :=
  pderiv_rename (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (Sum.inr l) P

private theorem w349370 {γ σ : Type} (c : γ → F) (t : σ → F) (l : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (pderiv l (subst c P)) = w021680 c t (pderiv (Sum.inr l) P) := by
  show aeval t (pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P)) = _
  rw [← w744713, w723645, aeval_def, algebraMap_int_eq]
  rfl

private theorem w436074 {ι κ : Type} [Fintype ι] (w : ι → F) (u v : κ → F) (t : F) (f : ι → κ) :
    ∑ l, w l * (u - t • v) (f l) = ∑ l, w l * u (f l) - t * ∑ l, w l * v (f l) := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem w907270 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 w172253 : v963597 σ r}
    {c₀ : 𝓛.γ → F} {c' : w172253.γ → F}
    {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (w552858 : w588642 𝓛 c₀ x V A) (j₀ : Fin 𝓛.s) (index : Fin w172253.s → Fin 𝓛.s) (w219502 : Function.Injective index)
    (w713276 : ∀ k, index k ≠ j₀) (he : ∀ k, w172253.e k = 𝓛.e (index k)) (hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k)
    (w579418 : ∀ i, w021680 c' x (w172253.ρ i) = w021680 c₀ x (𝓛.ρ i))
    (w345838 : (fun i => subst c' (w172253.ρ i)) = fun i => subst c₀ (𝓛.ρ i))
    (htan : ∀ v, w718181 w172253 c' x v ↔ w718181 𝓛 c₀ x v)
    (w468319 : w991101 (Finset.univ.map w172253.e) (fun i => subst c' (w172253.R i)) (x ∘ Sum.inl))
    (w908846 : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, w021680 c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (w172253.R i)) =
      w021680 c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i))) :
    ∃ A', w588642 w172253 c' x V A' := by
  classical
  set L : (σ ⊕ Fin r → F) → F := fun v =>
    ∑ l, w021680 c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (w172253.R (𝓛.e j₀))) * v (Sum.inl l)
  have hout : ∀ i, i ∉ Finset.univ.map w172253.e → i ≠ 𝓛.e j₀ → i ∉ Finset.univ.map 𝓛.e := by
    intro i hi hij hi'
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi'
    obtain ⟨k', rfl⟩ := hcover k fun h => hij (h ▸ rfl)
    exact hi (Finset.mem_map.2 ⟨k', Finset.mem_univ _, he k'⟩)
  have hL : L (A j₀) ≠ 0 := by
    intro h0
    have w573381 := w468319.2 (fun l => A j₀ (Sum.inl l)) (fun l hl => ?_) (fun i hi => ?_)
    · have h1 := congrFun w573381 (𝓛.e j₀)
      simp [w552858.w108307] at h1
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hl
      rw [he, w552858.w108307]
      simp [Ne.symm (w713276 k)]
    · simp only [w349370]
      by_cases hij : i = 𝓛.e j₀
      · subst hij
        rw [← h0]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp only [w908846 i hij]
        rw [← (w552858.w717806 j₀).2 i (hout i hi hij)]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun k => A (index k) - (L (A (index k)) / L (A j₀)) • A j₀,
    ⟨w552858.ne_zero, fun i => (w579418 i).trans (w552858.zero i), by rw [w345838]; exact w552858.w746881, w468319,
      w552858.dual, fun i => (htan _).2 (w552858.tangent i), fun i k => ?_, fun k => ⟨(htan _).2 fun i => ?_, fun i hi => ?_⟩⟩⟩
  · simp [he, w552858.w108307, w219502.eq_iff, (w713276 k).symm]
  · have h := w436074 (fun l => w021680 c₀ x (pderiv (Sum.inr l) (𝓛.ρ i))) (A (index k)) (A j₀)
      (L (A (index k)) / L (A j₀)) id
    simp only [id] at h
    rw [h, (w552858.w717806 _).1 i, (w552858.w717806 j₀).1 i, mul_zero, sub_zero]
  · by_cases hij : i = 𝓛.e j₀
    · subst hij
      rw [w436074]
      change L (A (index k)) - L (A (index k)) / L (A j₀) * L (A j₀) = 0
      rw [div_mul_cancel₀ _ hL, sub_self]
    · simp only [w908846 i hij]
      rw [w436074, (w552858.w717806 _).2 i (hout i hi hij), (w552858.w717806 j₀).2 i (hout i hi hij),
        mul_zero, sub_zero]

theorem w729126 : w301096 := by
  intro cut a G G' hG F _ _ σ _ _ r g 𝓛 c₀ x V A h hσ hS w552858 hrel
  classical
  obtain ⟨H, w152520, w403624, w620876, w387121⟩ := hrel
  have hN := w174109 hG g
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rw [Fintype.card_fin] at this
    exact this.trans hσ
  have w240261 := w925281 (g := g) hsa
  have h0 : 0 ≤ h := (w467624 _).trans (w620876 0)
  let toT : Fin 𝓛.s → Finset.univ.map 𝓛.e := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have w246284 : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, w469651⟩ := cut σ F F (Finset.univ.map 𝓛.e) (fun i => subst c₀ (𝓛.R i)) (x ∘ Sum.inl)
    (rename toT H) w552858.etale
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => w152520 (rename_injective _ w246284 (by rw [h', map_zero])))
    (by rw [aeval_rename]; exact w387121)
  obtain ⟨j₀, -, w095346⟩ := Finset.mem_map.1 j.2
  rw [← w095346] at w469651
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans w403624)
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun k => (J.equivFin.symm k : Fin 𝓛.s)
  have w219502 : Function.Injective index := fun k k' hk => J.equivFin.symm.injective (Subtype.ext hk)
  have w713276 : ∀ k, index k ≠ j₀ := fun k => (Finset.mem_erase.1 (J.equivFin.symm k).2).1
  have hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k := fun k hk =>
    ⟨J.equivFin ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → F := Sum.elim c₀ fun E => H.coeff (v495401 E)
  let D := w189505 ((ℓ.map Subtype.val).map Sum.inr) (w918557 𝓛.γ 𝓛.e g)
  let w172253 : v963597 σ r :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := 0
      s := J.card
      e := ⟨fun k => 𝓛.e (index k), 𝓛.e.injective.comp w219502⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => rename (Sum.map Sum.inl id) (𝓛.ρ i) }
  let c₁ : w172253.γ → F := c'
  have w428092 : Finset.univ.map w172253.e = (Finset.univ.map 𝓛.e).erase (𝓛.e j₀) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨fun h' => w713276 k (𝓛.e.injective h'), index k, rfl⟩
    · rintro ⟨hy, k, rfl⟩
      obtain ⟨k', hk'⟩ := hcover k fun h' => hy (h' ▸ rfl)
      exact ⟨k', show 𝓛.e (index k') = 𝓛.e k by rw [hk']⟩
  have hR : (fun i => subst c₁ (w172253.R i)) = Function.update (fun i => subst c₀ (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D (𝓛.e j₀)) = _
      rw [Function.update_self]
      show aeval (Sum.elim (fun k => C (c' k)) X) (w189505 ((ℓ.map Subtype.val).map Sum.inr)
        (w918557 𝓛.γ 𝓛.e g)) = rename Subtype.val (w189505 ℓ (rename toT H))
      rw [w182636, w269340 Subtype.val_injective, rename_rename]
      exact congrArg _ (w111150 c₀ 𝓛.e H w403624)
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, w664252]
  have w579418 : ∀ i, w021680 c₁ x (w172253.ρ i) = w021680 c₀ x (𝓛.ρ i) := fun i => by
    show w021680 c' x (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
    simp only [c', w800543]
  have w345838 : (fun i => subst c₁ (w172253.ρ i)) = fun i => subst c₀ (𝓛.ρ i) :=
    funext fun i => by
      show subst c' (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
      simp only [c', w664252]
  have htan : ∀ v, w718181 w172253 c₁ x v ↔ w718181 𝓛 c₀ x v := fun v => by
    unfold w718181
    refine forall_congr' fun i => ?_
    show ∑ l, w021680 c' x (pderiv (Sum.inr l) (rename (Sum.map Sum.inl id) (𝓛.ρ i))) * v l = 0 ↔ _
    simp only [c', w801105, w800543]
  have w468319 : w991101 (Finset.univ.map w172253.e) (fun i => subst c₁ (w172253.R i)) (x ∘ Sum.inl) := by
    rw [w428092, hR]; exact w469651
  have w908846 : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, w021680 c₁ (x ∘ Sum.inl) (pderiv (Sum.inr l) (w172253.R i)) =
      w021680 c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i)) := fun i hi l => by
    show w021680 c' _ (pderiv _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)) = _
    rw [Function.update_of_ne hi, w801105, w800543]
  obtain ⟨A', hA'⟩ := w907270 (w172253 := w172253) w552858 j₀ index w219502 w713276 (fun k => rfl) hcover w579418 w345838 htan w468319 w908846
  have hB : v992012 ((g + 1) ^ 𝓛.s + (𝓛.s * g + 1)) (w918557 𝓛.γ 𝓛.e g) :=
    ⟨(w898192 _).trans (Nat.le_add_left _ _),
      (w837957 _).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))⟩
  have hinj : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have w376249 : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)))
      (id : σ ⊕ Fin r → σ ⊕ Fin r)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have w469849 : g ≤ G' g := by omega
  refine ⟨w172253, c₁, A', ⟨?_, fun i => ?_, fun i => ?_⟩, hA', ?_, ?_, fun i f hf => ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have := hS.1
    omega
  · show v992012 (G' g) (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      refine w586498 ?_ (w890809 hB (w898192 _) _)
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + (𝓛.s * g + 1) * ℓ.length ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact (w616258 hinj).2 (w586498 w469849 (hS.2.1 i))
  · exact (w616258 w376249).2 (w586498 w469849 (hS.2.2 i))
  · show J.card < 𝓛.s
    have := Finset.card_erase_lt_of_mem (Finset.mem_univ j₀)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  · show 1 + ∑ k, ht (c' k) ≤ 1 + ∑ k, ht (c₀ k) + G' g * h
    rw [Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (v495401 E)) ≤ ((g + 1) ^ 𝓛.s : ℕ) * h := by
      refine (Finset.sum_le_sum fun E _ => w620876 _).trans ?_
      simp
    have h2 : (((g + 1) ^ 𝓛.s : ℕ) : ℝ) * h ≤ G' g * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (g + 1) ^ 𝓛.s ≤ G' g)) h0
    linarith
  · show rename (Sum.map Sum.inl id) (𝓛.ρ i) = _
    rw [hf, rename_rename]
    rfl

end w439130.v819083
