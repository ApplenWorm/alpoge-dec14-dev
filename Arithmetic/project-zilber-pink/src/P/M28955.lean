import P.M22660

set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain)

section
variable {κ : Type} (x : κ → ℂ)
def w097175 (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
@[simp] theorem w290581 : w097175 x 0 = 1 := rfl
@[simp] theorem w127881 (β β' : κ →₀ ℕ) : w097175 x (β + β') = w097175 x β * w097175 x β' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
@[simp] theorem w096916 (k : κ) (e : ℕ) : w097175 x (Finsupp.single k e) = x k ^ e := Finsupp.prod_single_index (pow_zero _)
theorem w571072 (n : ℕ) (β : κ →₀ ℕ) : w097175 x (n • β) = w097175 x β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, w127881, ih, pow_succ]
theorem w017025 {ι : Type} (s : Finset ι) (f : ι → κ →₀ ℕ) : w097175 x (∑ i ∈ s, f i) = ∏ i ∈ s, w097175 x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, w127881, ih]
theorem w568339 (y : κ → ℂ) (β : κ →₀ ℕ) : w097175 (fun k => x k * y k) β = w097175 x β * w097175 y β := by
  simp only [w097175, mul_pow, Finsupp.prod_mul]
theorem w430333 (s : ℂ) (β : κ →₀ ℕ) : w097175 (s • x) β = s ^ degree β * w097175 x β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [w127881, w127881, h, h', map_add, pow_add]; ring
  | single k e => simp [mul_pow]
theorem w154265 {κ' : Type} (f : κ' → κ) (β : κ' →₀ ℕ) : w097175 x (mapDomain f β) = w097175 (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem w678438 (β : κ →₀ ℕ) (a : ℂ) : eval x (monomial β a) = a * w097175 x β := eval_monomial
variable {x}
theorem w646339 {β : κ →₀ ℕ} : w097175 x β ≠ 0 ↔ ∀ k ∈ β.support, x k ≠ 0 :=
  Finset.prod_ne_zero_iff.trans (forall₂_congr fun _ h => pow_ne_zero_iff (Finsupp.mem_support_iff.1 h))
theorem w225183 {ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {y : κ → ℂ} (p : w478944 x y) :
    w478944 (v454453 α x) (v454453 α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => h i ▸ w430333 x s (α i)⟩
end

theorem w108307 {O : Type} [Fintype O] (G : Set (O → ℚ)) (y : O → ℂ) (w253539 : ∀ o, y o ≠ 0)
    (h : ∀ p q : O → ℕ, (∀ v ∈ G, ∑ o, (p o : ℚ) * v o = ∑ o, (q o : ℚ) * v o) → ∏ o, y o ^ p o = ∏ o, y o ^ q o) :
    ∃ w ∈ Submodule.span ℂ ((fun (v : O → ℚ) o => (v o : ℂ)) '' G), ∀ o, y o = ex (w o) := by
  choose w hw using fun o => (⟨_, w967139 (w253539 o)⟩ : ∃ w, ex w = y o)
  have e : ∀ (R : Type) [CommRing R] (a : O → ℤ) (v : O → R), ∑ o, (a o : R) * v o =
      ∑ o, ((a o).toNat : R) * v o - ∑ o, ((-a o).toNat : R) * v o := fun R _ a v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by
      rw [← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-a o).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  obtain ⟨n, hn⟩ := v757872 G w fun a ha => by
    rw [e]
    refine w623490 ?_
    simp only [w375358, w961412, hw]
    exact h _ _ fun v w573381 => sub_eq_zero.1 ((e ℚ a v).symm.trans (ha v w573381))
  exact ⟨_, hn, fun o => by rw [sub_eq_add_neg, w958366, ← Int.cast_neg, w158689, mul_one, hw]⟩

def w236842 : (w247873 g r M →₀ ℕ) →+ (w570889 r → ℕ) := Finsupp.liftAddHom fun k => AddMonoidHom.single (fun _ => ℕ) k.1
@[simp] theorem w749801 (k : w247873 g r M) (e : ℕ) : w236842 (Finsupp.single k e) = Pi.single k.1 e :=
  Finsupp.liftAddHom_apply_single _ _ _
def v504839 (c : w570889 r → w529675 g M) : (w570889 r → ℕ) →+ (w247873 g r M →₀ ℕ) :=
  ⟨⟨fun d => ∑ o, Finsupp.single (o, c o) (d o), by simp⟩, fun a b => by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]⟩
theorem w166883 (c : w570889 r → w529675 g M) (d : w570889 r → ℕ) : v504839 c d = ∑ o, Finsupp.single (o, c o) (d o) := rfl
@[simp] theorem w854069 (c : w570889 r → w529675 g M) (o : w570889 r) (e : ℕ) : v504839 c (Pi.single o e) = Finsupp.single (o, c o) e := by
  rw [w166883, Finset.sum_eq_single o (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
@[simp] theorem w129484 (c : w570889 r → w529675 g M) (d : w570889 r → ℕ) : w236842 (v504839 c d) = d := by
  simp only [w166883, map_sum, w749801, Finset.univ_sum_single]
theorem w099328 (x : w247873 g r M → ℂ) (c : w570889 r → w529675 g M) (d : w570889 r → ℕ) : w097175 x (v504839 c d) = ∏ o, x (o, c o) ^ d o := by
  simp only [w166883, w017025, w096916]
def wt {R : Type} [CommRing R] (v : w570889 r → R) : (w247873 g r M →₀ ℕ) →+ R :=
  ⟨⟨fun β => ∑ o, (w236842 β o : R) * v o, by simp⟩, fun a b => by
    simp only [map_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]⟩
theorem w547725 {R : Type} [CommRing R] (v : w570889 r → R) (β : w247873 g r M →₀ ℕ) : wt v β = ∑ o, (w236842 β o : R) * v o := rfl
@[simp] theorem w452299 {R : Type} [CommRing R] (v : w570889 r → R) (k : w247873 g r M) (e : ℕ) :
    wt v (Finsupp.single k e) = e * v k.1 := by
  rw [w547725, w749801, Finset.sum_eq_single k.1 (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
theorem w377246 (v : w570889 r → ℚ) (β : w247873 g r M →₀ ℕ) : (β.sum fun k e => (e : ℚ) * v k.1) = wt v β := by
  conv_rhs => rw [← β.sum_single, map_finsuppSum]
  simp only [w452299]
theorem w667225 (β : w247873 g r M →₀ ℕ) : wt (1 : w570889 r → ℚ) β = degree β := by
  rw [← w377246]; simp [Finsupp.sum, Finsupp.degree_apply]
theorem w400220 (w : w570889 r → ℂ) (β : w247873 g r M →₀ ℕ) : w097175 (fun k => ex (w k.1)) β = ex (wt w β) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [w287139]
  | add a b h h' => rw [w127881, h, h', map_add, w958366]
  | single k e => simp [w961412]
def w729349 (S : w599178 r ℚ) (o : w570889 r) : ℚ := v821038 o ⬝ᵥ S *ᵥ v821038 o
def w354531 (𝔲 : Sub r) : Set (w570889 r → ℚ) := insert 1 (w729349 '' 𝔲)
theorem w700094 {𝔲 : Sub r} {β β' : w247873 g r M →₀ ℕ} : w843587 𝔲 β β' ↔ ∀ v ∈ w354531 𝔲, wt v β = wt v β' := by
  rw [w354531, Set.forall_mem_insert, Set.forall_mem_image, w667225, w667225, Nat.cast_inj]
  exact and_congr_right' (forall₂_congr fun S _ => by rw [← w377246, ← w377246]; rfl)
theorem w837230 {𝔲 : Sub r} {β β' : w247873 g r M →₀ ℕ} (h : w236842 β = w236842 β') : w843587 𝔲 β β' :=
  w700094.2 fun v _ => by rw [w547725, w547725, h]
theorem w679042 (S S' : w300491 r) (o : w570889 r) : v157470 (S + S') o = v157470 S o + v157470 S' o := by
  rw [v157470, v157470, v157470, add_mulVec, dotProduct_add, add_div]
theorem w426820 (a : ℂ) (S : w300491 r) (o : w570889 r) : v157470 (a • S) o = a * v157470 S o := by
  rw [v157470, v157470, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
theorem w400287 (S : w599178 r ℚ) (o : w570889 r) : v157470 (S.map Rat.cast) o = w729349 S o / 2 := by
  simp [v157470, w729349, dotProduct, mulVec]
theorem w449209 (S : w300491 r) : v157470 S none = 0 := by simp [v157470, v821038, dotProduct]
theorem w697447 (S : w300491 r) (i : Fin r) (h) : v157470 S (some ⟨(i, i), h⟩) = S i i / 2 := by
  simp [v157470, v821038, dotProduct, mulVec, apply_ite (Rat.cast : ℚ → ℂ)]
theorem w402673 (S : w300491 r) {i j : Fin r} (n : i ≠ j) (h) :
    v157470 S (some ⟨(i, j), h⟩) = (S i i + S i j + S j i + S j j) / 2 := by
  rw [v157470, show (fun k => (v821038 (some ⟨(i, j), h⟩) k : ℂ)) = Pi.single i 1 + Pi.single j 1 from funext fun k => by
    by_cases a : k = i
    · simp [v821038, a, n]
    · by_cases b : k = j <;> simp [v821038, a, b, n.symm]]
  simp [mulVec_add]
  ring
theorem w409413 (w : w570889 r → ℂ) : ∃ S : w300491 r, S.IsSymm ∧ ∀ o, w o = w none + v157470 S o := by
  let u : Fin r → Fin r → ℂ := fun i j => w (some ⟨(min i j, max i j), min_le_max⟩) - w none
  have w419095 : ∀ i j, u j i = u i j := fun i j => by simp only [u, min_comm j, max_comm j]
  refine ⟨Matrix.of fun i j => if i = j then 2 * u i i else u i j - u i i - u j j, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · simp [h]
    · simp only [transpose_apply, of_apply, h, Ne.symm h, if_false, w419095 i j]; ring
  · rintro (_ | ⟨⟨i, j⟩, h⟩)
    · rw [w449209, add_zero]
    have : u i j = w (some ⟨(i, j), h⟩) - w none := by
      have h' : i ≤ j := h
      simp only [u, min_eq_left h', max_eq_right h']
    by_cases n : i = j
    · subst n; rw [w697447, of_apply, if_pos rfl, this]; ring
    · rw [w402673 _ n]
      simp only [of_apply, n, Ne.symm n, if_false, if_true, w419095 i j, this]; ring
theorem w238144 {S : w599178 r ℚ} (h : S.IsSymm) (e : w729349 S = 0) : S = 0 := by
  have z : ∀ o, v157470 (S.map Rat.cast) o = 0 := fun o => by simp [w400287, e]
  have d : ∀ i, S i i = 0 := fun i => by simpa [w697447] using z (some ⟨(i, i), le_rfl⟩)
  have o : ∀ i j, i < j → S i j = 0 := fun i j a => by
    simpa [w402673 _ a.ne, d, h.apply i j] using z (some ⟨(i, j), a.le⟩)
  ext i j
  rcases lt_trichotomy i j with a | rfl | a
  exacts [o i j a, d i, (h.apply j i).trans (o j i a)]
def v945348 (β : w247873 g r M →₀ ℕ) : w300491 r →ₗ[ℂ] ℂ where
  toFun S := wt (v157470 S) β
  map_add' S S' := by simp only [w547725, w679042, mul_add, Finset.sum_add_distrib]
  map_smul' a S := by simp only [w547725, w426820, Finset.mul_sum, mul_left_comm, smul_eq_mul, RingHom.id_apply]
theorem w193530 (β : w247873 g r M →₀ ℕ) (S : w599178 r ℚ) : v945348 β (S.map Rat.cast) = (wt (w729349 S) β / 2 : ℚ) := by
  change wt _ _ = _
  simp only [w547725, w400287, Finset.sum_div, mul_div_assoc]
  push_cast; rfl
theorem w304352 {𝔲 : Sub r} {β β' : w247873 g r M →₀ ℕ} (h : w843587 𝔲 β β') {S : w300491 r} (m : S ∈ w821985 ℂ 𝔲) : v945348 β S = v945348 β' S :=
  LinearMap.eqOn_span (by rintro _ ⟨A, a, rfl⟩; rw [w193530, w193530, w700094.1 h _ (.inr ⟨A, a, rfl⟩)]) m
theorem w041921 {𝔲 : Sub r} {w : w570889 r → ℂ} (h : w ∈ Submodule.span ℂ ((fun (v : w570889 r → ℚ) o => (v o : ℂ)) '' w354531 𝔲)) :
    ∃ a, ∃ S ∈ w821985 ℂ 𝔲, ∀ o, w o = a + v157470 S o := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, rfl | ⟨A, a, rfl⟩, rfl⟩ := hx
    · exact ⟨1, 0, zero_mem _, fun o => by simp [v157470]⟩
    · exact ⟨0, (2 : ℂ) • A.map Rat.cast, Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, a, rfl⟩), fun o => by
        rw [w426820, w400287]; ring⟩
  | zero => exact ⟨0, 0, zero_mem _, fun o => by simp [v157470]⟩
  | add x y _ _ a b =>
    obtain ⟨a, S, m, e⟩ := a
    obtain ⟨a', S', m', e'⟩ := b
    exact ⟨a + a', _, add_mem m m', fun o => by rw [Pi.add_apply, e, e', w679042]; ring⟩
  | smul t x _ a =>
    obtain ⟨a, S, m, e⟩ := a
    exact ⟨t * a, _, Submodule.smul_mem _ t m, fun o => by rw [Pi.smul_apply, e, w426820, smul_eq_mul]; ring⟩
theorem w494767 (l : w326116) (w747348 : w971503) {T : w300491 (g + r)} (h : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm)
    (β : w247873 g r M →₀ ℕ) : w097175 (co M (T + v394629 g S)) β = ex (v945348 β S) * w097175 (co M T) β := by
  rw [funext ((w933235 l w747348 h hS).2 M), w568339, w400220 (v157470 S)]; rfl
theorem w251867 (l : w326116) {𝔲 : Sub r} (h : ∀ S ∈ 𝔲, S.IsSymm) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    v460018 (v482476 g 𝔲) T = {T' | ∃ S ∈ w821985 ℂ 𝔲, T' = T + v394629 g S} := (((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲 h).2.2.2
theorem w917188 {𝔲 : Sub r} {x : w247873 g r M → ℂ} {n : ℕ} {α : Fin n → w247873 g r M →₀ ℕ}
    (h : ∀ s : Finset (w247873 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, w843587 𝔲 β β') → ∃ (γ : w247873 g r M →₀ ℕ) (e : ℕ),
      (∀ k ∈ γ.support, x k ≠ 0) ∧ ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ i, α (j i)) {β β' : w247873 g r M →₀ ℕ}
    (k : w843587 𝔲 β β') : ∃ (γ : w247873 g r M →₀ ℕ) (e : ℕ) (j j' : Fin e → Fin n), w097175 x γ ≠ 0 ∧ ∀ y,
      w097175 y β * w097175 y γ = ∏ i, v454453 α y (j i) ∧ w097175 y β' * w097175 y γ = ∏ i, v454453 α y (j' i) := by
  classical
  obtain ⟨γ, e, a, b⟩ := h {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [w837230 rfl, k, w700094.2 fun v h => (w700094.1 k v h).symm, w837230 rfl])
  obtain ⟨j, hj⟩ := b β (by simp)
  obtain ⟨j', hj'⟩ := b β' (by simp)
  exact ⟨γ, e, j, j', w646339.2 a, fun y => ⟨by rw [← w127881, hj, w017025]; rfl, by rw [← w127881, hj', w017025]; rfl⟩⟩

end w228282.C
