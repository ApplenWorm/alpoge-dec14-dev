module
public import P.M54820

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130

namespace w831822

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : v897773 ι)

def w729699 (γ : ℝ) : Set (v129527 (w080701.w702044 p) (fun _ : ι => 2)) :=
  {F | ∃ B : V.dependent → v129527 (w080701.w702044 p) (fun _ : ι => 2),
    (∀ i, B i ∈ w271546 p _ _ 1 γ) ∧ F = ∑ i, B i * (V.v064536 p i).coeff 1}

omit [Fintype ι] in
theorem w317318 (γ : ℝ) : 0 ∈ w729699 p V γ :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

omit [Fintype ι] in
theorem w778450 {γ : ℝ} {F G : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (hF : F ∈ w729699 p V γ) (hG : G ∈ w729699 p V γ) :
    F + G ∈ w729699 p V γ := by
  obtain ⟨B, hB, rfl⟩ := hF
  obtain ⟨B', hB', rfl⟩ := hG
  exact ⟨B + B', fun i => Submodule.add_mem _ (hB i) (hB' i),
    by simp [add_mul, Finset.sum_add_distrib]⟩

omit [Fintype ι] in
theorem w391296 {γ γ' : ℝ} (h : γ ≤ γ') {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (hF : F ∈ w729699 p V γ) : F ∈ w729699 p V γ' := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨B, fun i => w282860 (hB i) h, rfl⟩

omit [Fintype ι] in
theorem w886481 {γ γ' : ℝ} {G F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (hG : G ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 γ') (hF : F ∈ w729699 p V γ) :
    G * F ∈ w729699 p V (γ' + γ) := by
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨fun i => G * B i, fun i => w294710 hG (hB i), by simp [Finset.mul_sum, mul_assoc]⟩

def v702672 (s N : ℕ) (Q : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p))) : Prop :=
  ∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ s ∧ (Q.coeff m).totalDegree ≤ N

omit [Fintype ι] in
theorem v702672.mono {s s' N N' : ℕ}
    {Q : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p))}
    (h : v702672 p V s N Q) (hs : s ≤ s') (hN : N ≤ N') : v702672 p V s' N' Q :=
  fun m hm => ⟨(h m hm).1, (h m hm).2.1.trans hs, (h m hm).2.2.trans hN⟩

omit [Fintype ι] in
theorem v702672.add {s N : ℕ} {Q Q' : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p))}
    (h : v702672 p V s N Q) (h' : v702672 p V s N Q') : v702672 p V s N (Q + Q') := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  · by_cases hm' : m ∈ Q'.support
    · exact ⟨(h m hm).1, (h m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm).2.2 (h' m hm').2.2)⟩
    · rw [notMem_support_iff.1 hm', add_zero]
      exact h m hm
  · by_cases hm' : m ∈ Q.support
    · exact ⟨(h' m hm).1, (h' m hm).2.1,
        (totalDegree_add _ _).trans (max_le (h m hm').2.2 (h' m hm).2.2)⟩
    · rw [notMem_support_iff.1 hm', zero_add]
      exact h' m hm

omit [Fintype ι] in
theorem v702672.mul {s s' N N' : ℕ}
    {Q Q' : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p))}
    (h : v702672 p V s N Q) (h' : v702672 p V s' N' Q') :
    v702672 p V (s + s') (N + N') (Q * Q') := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul Q Q' hm)
  refine ⟨fun j hj => by simp [(h a ha).1 j hj, (h' b hb).1 j hj], ?_, ?_⟩
  · rw [map_add]
    exact Nat.add_le_add (h a ha).2.1 (h' b hb).2.1
  · rw [coeff_mul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
    by_cases hx1 : x.1 ∈ Q.support
    · by_cases hx2 : x.2 ∈ Q'.support
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ hx1).2.2 (h' _ hx2).2.2)
      · rw [notMem_support_iff.1 hx2, mul_zero, totalDegree_zero]
        exact Nat.zero_le _
    · rw [notMem_support_iff.1 hx1, zero_mul, totalDegree_zero]
      exact Nat.zero_le _

omit [Fintype ι] in
theorem w569698 (g : MvPolynomial ι (w080701.w702044 p)) :
    v702672 p V 0 g.totalDegree (C g) := by
  intro m hm
  obtain rfl : m = 0 := by
    by_contra w713276
    exact mem_support_iff.1 hm (by simp [coeff_C, Ne.symm w713276])
  exact ⟨fun _ _ => rfl, by simp, by simp [coeff_C]⟩

omit [Fintype ι] in
theorem w871035 {l : ι} (hl : l ∉ V.dependent) :
    v702672 p V 1 0 (X l : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p))) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  subst hm
  refine ⟨fun j hj => ?_, by simp, ?_⟩
  · have hlj : l ≠ j := fun h => hl (h ▸ hj)
    simp [hlj]
  · simp

omit [Fintype ι] in
theorem w933702 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p))}
    (h : v702672 p V s N Q) :
    w298478 _ Q ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 ((N : ℝ) / p + s) := by
  rw [w784932]
  refine Submodule.sum_mem _ fun m hm => ?_
  refine w282860 (w294710 (w679654 p _ _) (w706297 p _ m)) ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((Q.coeff m).totalDegree : ℝ) ≤ N := by exact_mod_cast (h m hm).2.2
  have h2 : ((m.degree : ℕ) : ℝ) ≤ s := by exact_mod_cast (h m hm).2.1
  have h3 : ((Q.coeff m).totalDegree : ℝ) / p ≤ N / p := div_le_div_of_nonneg_right h1 hp0.le
  linarith

def v469218 (s N : ℕ) (κ : ℝ) (F : v129527 (w080701.w702044 p) (fun _ : ι => 2)) : Prop :=
  ∃ Q, v702672 p V s N Q ∧ V.w647281 p ^ s * F - w298478 _ Q ∈ w729699 p V κ

omit [Fintype ι] in
theorem v469218.v558824 {s N N' : ℕ} {κ κ' : ℝ} {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (h : v469218 p V s N κ F) (hN : N ≤ N') (hκ : κ ≤ κ') : v469218 p V s N' κ' F := by
  obtain ⟨Q, hQ, hF⟩ := h
  exact ⟨Q, v702672.mono p V hQ le_rfl hN, w391296 p V hκ hF⟩

omit [Fintype ι] in
theorem w798129 : v469218 p V 0 0 0 1 := by
  refine ⟨C 1, v702672.mono p V (w569698 p V 1) le_rfl (by simp), ?_⟩
  simpa [w298478] using w317318 p V 0

omit [Fintype ι] [DecidableEq ι] in
theorem w523936 (K : Type) [CommRing K] (g : MvPolynomial ι K) :
    w298478 K (C g) = w189317 K g := by
  simp [w298478]

omit [Fintype ι] [DecidableEq ι] in
theorem w484430 (l : ι) :
    (X (w614688 l) : v129527 (w080701.w702044 p) (fun _ : ι => 2)) ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 (1 / p) := by
  have h := w679654 p (w080701.w702044 p) (X l)
  simpa [w189317] using h

omit [Fintype ι] [DecidableEq ι] in
theorem w157706 (l : ι) :
    (X (w830928 l) : v129527 (w080701.w702044 p) (fun _ : ι => 2)) ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 1 := by
  have h := w706297 p (w080701.w702044 p) (Finsupp.single l 1)
  simpa [w887490, Finsupp.prod_single_index] using h

omit [Fintype ι] in
theorem w411484 :
    V.w647281 p ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 V.Δ.totalDegree := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [w382182]
  refine w282860 (w539713 (w679654 p _ _) p) ?_
  have : (((map (Int.castRingHom (w080701.w702044 p)) V.Δ).totalDegree : ℕ) : ℝ) ≤
      V.Δ.totalDegree := by exact_mod_cast w889084 _ _
  rw [mul_div_assoc', div_le_iff₀ hp0]
  nlinarith

omit [Fintype ι] in
theorem v469218.w015328 {s N : ℕ} {κ : ℝ} {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (h : v469218 p V s N κ F) (l : ι) :
    v469218 p V s (N + 1) (κ + 1 / p) (X (w614688 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (X l) * Q,
    v702672.mono p V (v702672.mul p V (w569698 p V (X l)) hQ) (by omega) (by simp; omega),
    ?_⟩
  have e : V.w647281 p ^ s * (X (w614688 l) * F) - w298478 _ (C (X l) * Q) =
      X (w614688 l) * (V.w647281 p ^ s * F - w298478 _ Q) := by
    rw [map_mul, w523936]
    simp only [w189317, aeval_X]
    ring
  rw [e, add_comm κ]
  exact w886481 p V (w484430 p l) hF

omit [Fintype ι] in
theorem v469218.w183583 {s N M : ℕ} {κ w568087 R : ℝ}
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} (h : v469218 p V s N κ F) (hκ : 0 ≤ κ)
    (w546330 : 0 ≤ w568087) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p)))
    (hL : v702672 p V 1 M L)
    (hI : V.w647281 p * X (w830928 l) - w298478 _ L ∈ w729699 p V w568087)
    (hR : (N : ℝ) / p + s ≤ R) :
    v469218 p V (s + 1) (M + N) (κ + (w568087 + V.Δ.totalDegree + 1 + R))
      (X (w830928 l) * F) := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨L * Q, v702672.mono p V (v702672.mul p V hL hQ) (by omega) le_rfl, ?_⟩
  have e : V.w647281 p ^ (s + 1) * (X (w830928 l) * F) - w298478 _ (L * Q) =
      (V.w647281 p * X (w830928 l)) * (V.w647281 p ^ s * F - w298478 _ Q) +
        w298478 _ Q * (V.w647281 p * X (w830928 l) - w298478 _ L) := by
    rw [map_mul]
    ring
  rw [e]
  have w647932 : (0 : ℝ) ≤ V.Δ.totalDegree := by positivity
  have w221876 : (0 : ℝ) ≤ R := le_trans (by positivity) hR
  refine w778450 p V (w391296 p V ?_
    (w886481 p V (w294710 (w411484 p V) (w157706 p l)) hF))
    (w391296 p V ?_ (w886481 p V (w933702 p V hQ) hI))
  · linarith
  · linarith

omit [Fintype ι] in
theorem v469218.v310850 {s N : ℕ} {κ : ℝ} {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (h : v469218 p V s N κ F) :
    v469218 p V (s + 1) (p * V.Δ.totalDegree + N) (V.Δ.totalDegree + κ) F := by
  obtain ⟨Q, hQ, hF⟩ := h
  refine ⟨C (map (Int.castRingHom (w080701.w702044 p)) V.Δ ^ p) * Q,
    v702672.mono p V (v702672.mul p V (w569698 p V _) hQ) (by omega) ?_, ?_⟩
  · refine Nat.add_le_add_right ((totalDegree_pow _ _).trans ?_) _
    exact Nat.mul_le_mul_left _ (w889084 _ _)
  · have e : V.w647281 p ^ (s + 1) * F -
        w298478 _ (C (map (Int.castRingHom (w080701.w702044 p)) V.Δ ^ p) * Q) =
        V.w647281 p * (V.w647281 p ^ s * F - w298478 _ Q) := by
      rw [map_mul, w523936, map_pow, ← w382182]
      ring
    rw [e]
    exact w886481 p V (w411484 p V) hF

omit [Fintype ι] in
theorem v702672.v480196 {s N : ℕ} {Q : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p))}
    (h : v702672 p V s N Q) : v702672 p V s N (-Q) := by
  intro m hm
  rw [support_neg] at hm
  rw [coeff_neg, totalDegree_neg]
  exact h m hm

omit [Fintype ι] in
theorem v702672.v078602 {s N : ℕ} {α : Type} (t : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial ι (w080701.w702044 p)))
    (h : ∀ a ∈ t, v702672 p V s N (f a)) : v702672 p V s N (∑ a ∈ t, f a) :=
  Finset.sum_induction f (v702672 p V s N) (fun _ _ => v702672.add p V)
    (fun m hm => by simp at hm) h

omit [Fintype ι] in
theorem v469218.w761549 {s N : ℕ} {κ : ℝ} {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (h : v469218 p V s N κ F) (l : ι) (e : ℕ) :
    v469218 p V s (N + e) (κ + e / p) (X (w614688 l) ^ e * F) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have h1 := v469218.w015328 p V ih l
    rw [pow_succ', mul_assoc]
    refine v469218.v558824 p V h1 (by omega) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem v469218.w360424 {s N M : ℕ} {κ w568087 R : ℝ}
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} (h : v469218 p V s N κ F) (hκ : 0 ≤ κ)
    (w546330 : 0 ≤ w568087) (l : ι) (L : MvPolynomial ι (MvPolynomial ι (w080701.w702044 p)))
    (hL : v702672 p V 1 M L)
    (hI : V.w647281 p * X (w830928 l) - w298478 _ L ∈ w729699 p V w568087) (e : ℕ)
    (hR : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R) :
    v469218 p V (s + e) (N + e * M) (κ + e * (w568087 + V.Δ.totalDegree + 1 + R))
      (X (w830928 l) ^ e * F) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w221876 : 0 ≤ R := le_trans (by positivity) hR
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hR' : ((N + e * M : ℕ) : ℝ) / p + (s + e) ≤ R := by
      refine le_trans ?_ hR
      have : ((N + e * M : ℕ) : ℝ) ≤ ((N + (e + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : N + e * M ≤ N + (e + 1) * M)
      have := div_le_div_of_nonneg_right this hp0.le
      push_cast at this ⊢
      linarith
    have hκ' : 0 ≤ κ + e * (w568087 + V.Δ.totalDegree + 1 + R) := by positivity
    have h1 := v469218.w183583 (R := R) p V (ih hR') hκ' w546330 l L hL hI
      (by push_cast at hR' ⊢; linarith)
    rw [pow_succ', mul_assoc, show s + (e + 1) = s + e + 1 by omega]
    refine v469218.v558824 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem v469218.w924550 {s N : ℕ} {κ : ℝ} {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (h : v469218 p V s N κ F) (t : ℕ) :
    v469218 p V (s + t) (N + t * (p * V.Δ.totalDegree)) (κ + t * V.Δ.totalDegree) F := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := v469218.v310850 p V ih
    rw [show s + (t + 1) = s + t + 1 by omega]
    refine v469218.v558824 p V h1 (by nlinarith) (le_of_eq ?_)
    push_cast
    ring

omit [Fintype ι] in
theorem w047626 (s N : ℕ) (κ : ℝ) : v469218 p V s N κ 0 := by
  refine ⟨0, fun m hm => by simp at hm, ?_⟩
  simpa using w317318 p V κ

omit [Fintype ι] in
theorem v469218.add {s N : ℕ} {κ : ℝ} {F G : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (hF : v469218 p V s N κ F) (hG : v469218 p V s N κ G) : v469218 p V s N κ (F + G) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  obtain ⟨Q', hQ', h2⟩ := hG
  refine ⟨Q + Q', v702672.add p V hQ hQ', ?_⟩
  have e : V.w647281 p ^ s * (F + G) - w298478 _ (Q + Q') =
      (V.w647281 p ^ s * F - w298478 _ Q) + (V.w647281 p ^ s * G - w298478 _ Q') := by
    rw [map_add]
    ring
  rw [e]
  exact w778450 p V h1 h2

omit [Fintype ι] in
theorem v469218.v338785 {s N : ℕ} {κ : ℝ} {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (hF : v469218 p V s N κ F) (c : w080701.w702044 p) : v469218 p V s N κ (C c * F) := by
  obtain ⟨Q, hQ, h1⟩ := hF
  refine ⟨C (C c) * Q, v702672.mono p V (v702672.mul p V (w569698 p V (C c)) hQ)
    (by omega) (by simp), ?_⟩
  have e : V.w647281 p ^ s * (C c * F) - w298478 _ (C (C c) * Q) =
      C c * (V.w647281 p ^ s * F - w298478 _ Q) := by
    rw [map_mul, w523936]
    simp only [w189317, aeval_C, algebraMap_eq]
    ring
  rw [e]
  have hc : (C c : v129527 (w080701.w702044 p) (fun _ : ι => 2)) ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 0 := by
    have h2 := w679654 (ι := ι) p (w080701.w702044 p) (C c)
    simpa [w189317] using h2
  simpa using w886481 p V hc h1

def w601653 (a : v174850 (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : v973332 (fun _ : ι => 2) => v.1.2) a

def w086128 (a : v174850 (fun _ : ι => 2)) : ℕ :=
  Finsupp.weight (fun v : v973332 (fun _ : ι => 2) => 1 - v.1.2) a

omit [Fintype ι] [DecidableEq ι] in
theorem w192650 (a : v174850 (fun _ : ι => 2)) :
    v957260 p 1 a = (w086128 a : ℝ) / p + w601653 a := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction with
  | zero => simp [v957260, w086128, w601653]
  | single_add v e a _ _ ih =>
    have h1 : v957260 p 1 (Finsupp.single v e + a) = v957260 p 1 (Finsupp.single v e) + v957260 p 1 a :=
      map_add _ _ _
    have e1 : w601653 (Finsupp.single v e + a) = e * v.1.2 + w601653 a := by
      rw [w601653, w601653, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : w086128 (Finsupp.single v e + a) = e * (1 - v.1.2) + w086128 a := by
      rw [w086128, w086128, map_add, Finsupp.weight_single, smul_eq_mul]
    have w694113 : v957260 p 1 (Finsupp.single v e) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ 2) := by
      rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
      simp [w269440]
    rw [h1, ih, e1, e2, w694113]
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    · push_cast
      field_simp
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem w299038 (g : MvPolynomial ι ℤ) :
    w199037 p (fun _ : ι => 2) (w080701.w702044 p) (map (Int.castRingHom _) g) =
      w189317 (w080701.w702044 p) (map (Int.castRingHom _) g ^ p) := by
  induction g using MvPolynomial.induction_on with
  | C n =>
    have hn : ((n : MvPolynomial ι (w080701.w702044 p))) ^ p = n := by
      rw [← frobenius_def, map_intCast]
    simp [w189317, hn]
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, add_pow_char, map_add]
  | mul_X f l hf =>
    rw [map_mul, map_mul, hf, mul_pow, map_mul]
    congr 1
    simp [w199037, w317477, w189317, w614688]

end w831822

end w439130.w611278
