import Mathlib

noncomputable section

open Submodule Set MvPolynomial

namespace w675311.K.w729738

variable {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ}

def v847465 (η : Fin r → Derivation k E E) (w : List (Fin r)) (a : E) : E := w.foldr (fun i f => η i f) a

def v156606 (η : Fin r → Derivation k E E) (L : ℕ) : Submodule E (E → E) := span E (v847465 η '' {w | w.length < L})

theorem w005267 (η : Fin r → Derivation k E E) (L : ℕ) : v156606 η L ≤ v156606 η (L + 1) :=
  span_mono (image_mono fun _ h => Nat.lt_succ_of_lt h)

theorem w559198 (η : Fin r → Derivation k E E) (L : ℕ) (i : Fin r) (T : E → E) (h : T ∈ v156606 η L) :
    (fun a => η i (T a)) ∈ v156606 η (L + 1) := by
  induction h using span_induction with
  | mem T h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact subset_span ⟨i :: w, Nat.succ_lt_succ hw, rfl⟩
  | zero =>
    have : (fun a => η i ((0 : E → E) a)) = 0 := by funext a; simp
    rw [this]; exact zero_mem _
  | add S T _ _ hS hT =>
    have : (fun a => η i ((S + T) a)) = (fun a => η i (S a)) + fun a => η i (T a) := by funext a; simp
    rw [this]; exact add_mem hS hT
  | smul c T h hT =>
    have : (fun a => η i ((c • T) a)) = c • (fun a => η i (T a)) + η i c • T := by
      funext a; simp [mul_comm]
    rw [this]; exact add_mem (smul_mem _ _ hT) (smul_mem _ _ (w005267 η L h))

theorem v639631 (η : Fin r → Derivation k E E)
    (w005232 : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) {w w' : List (Fin r)}
    (h : w.Perm w') : v847465 η w - v847465 η w' ∈ v156606 η w.length := by
  induction h with
  | nil => simp
  | @cons i w w' _ ih =>
    have : v847465 η (i :: w) - v847465 η (i :: w') = fun a => η i ((v847465 η w - v847465 η w') a) := by
      funext a; simp [v847465]
    rw [this]; exact w559198 η _ i _ ih
  | swap i j w =>
    obtain ⟨b, hb⟩ := w005232 j i
    have : v847465 η (j :: i :: w) - v847465 η (i :: j :: w) = ∑ l, b l • v847465 η (l :: w) := by
      funext a
      have := hb (v847465 η w a)
      simpa [v847465, Finset.sum_apply] using this
    rw [this]
    exact sum_mem fun l _ => smul_mem _ _ (subset_span ⟨l :: w, by simp, rfl⟩)
  | trans h1 _ ih1 ih2 =>
    have := add_mem ih1 (h1.length_eq ▸ ih2)
    simpa using this

theorem v302180 (r L : ℕ) : ∃ rep : (Fin r → Fin (L + 1)) → List (Fin r), (∀ e, (rep e).length ≤ L) ∧
    ∀ w : List (Fin r), w.length ≤ L → ∃ e, w.Perm (rep e) := by
  classical
  have : ∀ e : Fin r → Fin (L + 1), ∃ w : List (Fin r), w.length ≤ L ∧
      ∀ w' : List (Fin r), w'.length ≤ L → (∀ i, w'.count i = e i) → w'.Perm w := fun e => by
    by_cases h : ∃ w : List (Fin r), w.length ≤ L ∧ ∀ i, w.count i = e i
    · obtain ⟨w, h1, h2⟩ := h
      exact ⟨w, h1, fun w' _ h => List.perm_iff_count.2 fun i => (h i).trans (h2 i).symm⟩
    · exact ⟨[], Nat.zero_le _, fun w' h1 h2 => (h ⟨w', h1, h2⟩).elim⟩
  choose rep h1 h2 using this
  exact ⟨rep, h1, fun w hw => ⟨fun i => ⟨w.count i, Nat.lt_succ_of_le (List.count_le_length.trans hw)⟩,
    h2 _ w hw fun _ => rfl⟩⟩

theorem w043400 (η : Fin r → Derivation k E E)
    (w005232 : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) {J : Type} [Fintype J]
    (a b : J → E) (L : ℕ) (h : ∀ w : List (Fin r), w.length ≤ L → ∃ w', w.Perm w' ∧ ∑ j, a j * v847465 η w' (b j) = 0) :
    ∀ w : List (Fin r), w.length ≤ L → ∑ j, a j * v847465 η w (b j) = 0 := by
  let φ : (E → E) →ₗ[E] E := ∑ j, a j • LinearMap.proj (b j)
  have hφ : ∀ T, φ T = ∑ j, a j * T (b j) := fun T => by simp [φ, LinearMap.sum_apply]
  have : ∀ m, ∀ w : List (Fin r), w.length = m → w.length ≤ L → φ (v847465 η w) = 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w hm hw
      obtain ⟨w', hp, h0⟩ := h w hw
      have h1 : v156606 η w.length ≤ LinearMap.ker φ := span_le.2 (by
        rintro _ ⟨v, w573381, rfl⟩
        exact ih v.length (hm ▸ w573381) v rfl ((le_of_lt w573381).trans hw))
      have h2 := h1 (v639631 η w005232 hp)
      rw [LinearMap.mem_ker, map_sub, hφ (v847465 η w'), h0, sub_zero] at h2
      exact h2
  intro w hw
  rw [← hφ]; exact this _ w rfl hw

theorem w369498 {W : Submodule k E} (h : (1 : E) ∈ W) {m m' : ℕ} (hm : m ≤ m') : W ^ m ≤ W ^ m' := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih =>
    intro a ha
    rw [pow_succ, ← mul_one a]
    exact mul_mem_mul (ih ha) h

theorem w019502 {W : Submodule k E} {m m' : ℕ} {a b : E} (ha : a ∈ W ^ m) (hb : b ∈ W ^ m') : a * b ∈ W ^ (m + m') := by
  rw [pow_add]; exact mul_mem_mul ha hb

theorem w281106 {W : Submodule k E} (h : (1 : E) ∈ W) {n M : ℕ} (y : Fin n → E) (hy : ∀ i, y i ∈ W)
    (e : Fin n → Fin (M + 1)) : ∏ i, y i ^ (e i : ℕ) ∈ W ^ (n * M) := by
  have : ∀ s : Finset (Fin n), ∏ i ∈ s, y i ^ (e i : ℕ) ∈ W ^ (s.card * M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [Submodule.one_le.1 le_rfl]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      exact w019502 (w369498 h (Nat.le_of_lt_succ (e i).2) (pow_mem_pow W (hy i) _)) ih
  simpa using this Finset.univ

theorem w945438 {W : Submodule k E} (h : (1 : E) ∈ W) {c : ℕ} (D : Derivation k E E) (hD : ∀ a ∈ W, D a ∈ W ^ c) (m : ℕ) :
    ∀ a ∈ W ^ m, D a ∈ W ^ (m + c) := by
  induction m with
  | zero =>
    intro a ha
    rw [pow_zero, Submodule.mem_one] at ha
    obtain ⟨y, rfl⟩ := ha
    simp
  | succ m ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem (w369498 h (by omega) (w019502 hx (hD y hy))) (w369498 h (by omega) (w019502 (m := 1) ?_ (ih x hx)))
    rwa [pow_one]

theorem w616575 {W : Submodule k E} (h : (1 : E) ∈ W) {c : ℕ} (η : Fin r → Derivation k E E)
    (hD : ∀ i, ∀ a ∈ W, η i a ∈ W ^ c) (m : ℕ) (a : E) (ha : a ∈ W ^ m) (w : List (Fin r)) :
    v847465 η w a ∈ W ^ (m + c * w.length) := by
  induction w with
  | nil => simpa [v847465] using ha
  | cons i w ih =>
    rw [List.length_cons, Nat.mul_succ, ← add_assoc]
    exact w945438 h (η i) (hD i) _ _ ih

theorem w243336 {W : Submodule k E} (h : (1 : E) ∈ W) {s : Set E} (hs : s ⊆ W) {a : E} (ha : a ∈ Algebra.adjoin k s) :
    ∃ c, a ∈ W ^ c := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact hs hx⟩
  | algebraMap y => exact ⟨0, by rw [pow_zero]; exact algebraMap_mem y⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, add_mem (w369498 h (by omega) hc) (w369498 h (by omega) hd)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, w019502 hc hd⟩

theorem w370779 {n : ℕ} (z : Fin n → E) (η : Fin r → Derivation k E E) (A : Subalgebra k E) (hA : A.FG)
    (hz : ∀ i, z i ∈ A) (hη : ∀ i, ∀ a ∈ A, η i a ∈ A) : ∃ (l c : ℕ) (x : Fin l → E),
    (∀ i, z i ∈ span k (range (Fin.cons 1 x : Fin (l + 1) → E)) ^ c) ∧
      ∀ i, ∀ a ∈ span k (range (Fin.cons 1 x : Fin (l + 1) → E)),
        η i a ∈ span k (range (Fin.cons 1 x : Fin (l + 1) → E)) ^ c := by
  obtain ⟨s, rfl⟩ := hA
  let x : Fin s.card → E := fun i => s.equivFin.symm i
  let W := span k (range (Fin.cons 1 x : Fin (s.card + 1) → E))
  have h1 : (1 : E) ∈ W := subset_span ⟨0, rfl⟩
  have hs : (s : Set E) ⊆ W := fun a ha => subset_span ⟨(s.equivFin ⟨a, ha⟩).succ, by simp [x]⟩
  choose c hc using fun i => w243336 h1 hs (hz i)
  choose d hd using fun (p : Fin r × Fin s.card) =>
    w243336 h1 hs (hη p.1 (x p.2) (Algebra.subset_adjoin (s.equivFin.symm p.2).2))
  refine ⟨s.card, ∑ i, c i + ∑ p, d p, x, fun i => w369498 h1 ?_ (hc i), fun i a ha => ?_⟩
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  · induction ha using span_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · exact w369498 h1 ((Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans
          (Nat.le_add_left _ _)) (hd (i, j))
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [Derivation.map_smul]; exact smul_mem _ _ ha

def ex {n M : ℕ} (e : Fin n → Fin (M + 1)) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => e i

theorem w421392 {R : Type} [CommRing R] {n M : ℕ} (g : (Fin n → Fin (M + 1)) → R) (e : Fin n → Fin (M + 1)) :
    (∑ e', monomial (ex e') (g e') : MvPolynomial (Fin n) R).coeff (ex e) = g e := by
  classical
  rw [coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro e' _ h
    rw [coeff_monomial, ite_eq_right]
    intro h'
    exact h (funext fun i => Fin.ext (by simpa [ex] using DFunLike.congr_fun h' i))
  · simp

theorem w357666 {n M : ℕ} (g : (Fin n → Fin (M + 1)) → E) (F : (Fin n →₀ ℕ) → E) (P : MvPolynomial (Fin n) E)
    (hP : P = ∑ e', monomial (ex e') (g e')) : ∑ α : P.support, P.coeff α * F α = ∑ e, g e * F (ex e) := by
  let ψ : MvPolynomial (Fin n) E →ₗ[E] E := (basisMonomials (Fin n) E).constr E F
  have hψ : ∀ α c, ψ (monomial α c) = c * F α := fun α c => by
    have : (monomial α c : MvPolynomial (Fin n) E) = c • basisMonomials (Fin n) E α := by
      simp [smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis, smul_eq_mul]
  have h1 : ψ P = ∑ α : P.support, P.coeff α * F α := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_coe_sort P.support fun α => P.coeff α * F α]
    exact Finset.sum_congr rfl fun α _ => hψ _ _
  rw [← h1, hP, map_sum]
  exact Finset.sum_congr rfl fun α _ => hψ _ _

theorem v952775 (n r C c H : ℕ) : ∃ M, (C * ((n + (r + 1)) * M) + 1) ^ r *
    (H * (c * ((n + (r + 1)) * M) + (c * ((n + (r + 1)) * M) + c * (C * ((n + (r + 1)) * M))) + 1) ^ n) <
      (M + 1) ^ (r + 1) * (M + 1) ^ n := by
  set s := n + (r + 1)
  set B := C * s + 1
  set B' := c * s + (c * s + c * (C * s)) + 1
  refine ⟨B ^ r * H * B' ^ n, ?_⟩
  set M := B ^ r * H * B' ^ n with hM
  have h1 : C * (s * M) + 1 ≤ B * (M + 1) := by simp only [B]; nlinarith [Nat.zero_le (C * s), Nat.zero_le M]
  have h2 : c * (s * M) + (c * (s * M) + c * (C * (s * M))) + 1 ≤ B' * (M + 1) := by
    simp only [B']; nlinarith [Nat.zero_le (c * s), Nat.zero_le M, Nat.zero_le (c * (C * s))]
  calc _ ≤ (B * (M + 1)) ^ r * (H * (B' * (M + 1)) ^ n) := by gcongr
    _ = M * ((M + 1) ^ r * (M + 1) ^ n) := by rw [mul_pow, mul_pow]; conv_rhs => rw [hM]; rw [← hM]; 
                                              nth_rewrite 3 [hM]; ring
    _ < (M + 1) * ((M + 1) ^ r * (M + 1) ^ n) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M) (by positivity)
    _ = _ := by ring

theorem v537254 {n : ℕ} (z : Fin n → E) (hz : AlgebraicIndependent k z) (η : Fin r → Derivation k E E)
    (w005232 : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) (V W : Submodule k E)
    (hV : (1 : E) ∈ V) (hzV : ∀ i, z i ∈ V) (u : Fin (r + 1) → E) (hu : ∀ i, u i ∈ V) (hW : (1 : E) ∈ W) (hfg : W.FG)
    (c H C : ℕ) (hVW : V ≤ W ^ c) (hη : ∀ i, ∀ a ∈ W, η i a ∈ W ^ c)
    (hH : ∀ N, Module.finrank k ↥(W ^ N) ≤ H * (N + 1) ^ n)
    (w513829 : ∀ (N : ℕ) (J : Type) [Fintype J] (a b : J → E), (∀ j, a j ∈ V ^ N ∧ b j ∈ V ^ N) →
      (∀ w : List (Fin r), w.length ≤ C * N → ∑ j, a j * v847465 η w (b j) = 0) → ∀ w, ∑ j, a j * v847465 η w (b j) = 0) :
    ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧ ∀ w, ∑ α : P.support, P.coeff α * v847465 η w (∏ i, u i ^ α.1 i) = 0 := by
  classical
  obtain ⟨M, hM⟩ := v952775 n r C c H
  set N := (n + (r + 1)) * M with hN
  obtain ⟨rep, hr1, w367731⟩ := v302180 r (C * N)
  have w830813 : ∀ β : Fin n → Fin (M + 1), ∏ i, z i ^ (β i : ℕ) ∈ V ^ N := fun β =>
    w369498 hV (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (w281106 hV z hzV β)
  have w506213 : ∀ α : Fin (r + 1) → Fin (M + 1), ∏ i, u i ^ (α i : ℕ) ∈ V ^ N := fun α =>
    w369498 hV (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) (w281106 hV u hu α)
  have w974735 : V ^ N ≤ W ^ (c * N) := (pow_le_pow_left' hVW N).trans_eq (pow_mul W c N).symm
  let K := c * N + (c * N + c * (C * N))
  let v : (Fin (r + 1) → Fin (M + 1)) × (Fin n → Fin (M + 1)) → (Fin r → Fin (C * N + 1)) → ↥(W ^ K) := fun p e =>
    ⟨(∏ i, z i ^ (p.2 i : ℕ)) * v847465 η (rep e) (∏ i, u i ^ (p.1 i : ℕ)), w019502 (w974735 (w830813 p.2))
      (w369498 hW (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hr1 e)) _) (w616575 hW η hη _ _ (w974735 (w506213 p.1)) (rep e)))⟩
  have : Module.Finite k ↥(W ^ K) := Module.Finite.iff_fg.2 (hfg.pow K)
  have w573381 : ¬ LinearIndependent k v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul] at h1
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Finset.card_univ] at h1
    exact absurd (h1.trans (Nat.mul_le_mul_left _ (hH K))) (not_le.2 hM)
  obtain ⟨g, hg, ⟨α₀, β₀⟩, w713276⟩ := Fintype.not_linearIndependent_iff.1 w573381
  let a : (Fin (r + 1) → Fin (M + 1)) → E := fun α => ∑ β, g (α, β) • ∏ i, z i ^ (β i : ℕ)
  have ha : a α₀ ≠ 0 := fun h => w713276 (by
    have h1 : aeval z (∑ β, monomial (ex β) (g (α₀, β)) : MvPolynomial (Fin n) k) = 0 := by
      rw [← h, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Algebra.smul_def]
      simp [ex]
    have h2 := w421392 (fun β => g (α₀, β)) β₀
    rw [algebraicIndependent_iff.1 hz _ h1] at h2
    simpa using h2.symm)
  refine ⟨∑ α, monomial (ex α) (a α), fun h => ha ?_, fun w => ?_⟩
  · have h2 := w421392 a α₀
    rw [h] at h2
    simpa using h2.symm
  · rw [w357666 a (fun γ => v847465 η w (∏ i, u i ^ γ i)) _ rfl]
    refine w513829 N _ a (fun α => ∏ i, u i ^ (α i : ℕ)) (fun α => ⟨sum_mem fun β _ => smul_mem _ _ (w830813 β), w506213 α⟩)
      (w043400 η w005232 _ _ _ fun w hw => ?_) w
    obtain ⟨e, he⟩ := w367731 w hw
    refine ⟨_, he, ?_⟩
    have h1 := congrArg Subtype.val (congrFun hg e)
    simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul, v, Fintype.sum_prod_type,
      Pi.zero_apply, ZeroMemClass.coe_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [a, Finset.sum_mul, smul_mul_assoc]

end w675311.K.w729738
