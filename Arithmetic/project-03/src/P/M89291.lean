module
public import P.M52403
public import P.M50197
public import P.M67187
public import P.M73028
public import P.M00630
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial Matrix w439130.V.w618655

namespace w204743

theorem w455986 : w997363 := by
  intro F V _ _ _ _ U m hm h0 w239453 w hw
  classical
  obtain ⟨b, w105713, w477261, hli⟩ := exists_linearIndependent F U
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  have hcard : Fintype.card b ≤ m := hli.fintype_card_le_finrank.trans hm
  have hw' : w ∈ Submodule.span F (Set.range ((↑) : b → V)) := by rw [Subtype.range_coe, w477261]; exact hw
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F)).mp hw'
  obtain ⟨ι⟩ : Nonempty (b ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend ι (fun x => f x • (x : V)) 0, fun j => ?_, ?_⟩
  · by_cases h : ∃ x, ι x = j
    · obtain ⟨x, rfl⟩ := h
      rw [ι.injective.extend_apply]; exact w239453 _ _ (w105713 x.2)
    · rw [Function.extend_apply' _ _ _ h]; exact h0
  · rw [← hf, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj => ?_, Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ => ι.injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hj (by simp [← hx])]; rfl

theorem w934263 {R E : Type} [CommRing R] {k : ℕ} (f : E → E → R) (I₀ : Fin k → E) (c : E → Fin k → R)
    (hl : ∀ e e', f e e' = ∑ i, c e i * f (I₀ i) e') (hr : ∀ e e', f e e' = ∑ i, c e' i * f e (I₀ i))
    (I I' : Fin k → E) :
    (Matrix.of fun a b => f (I a) (I' b)).det = (Matrix.of fun a i => c (I a) i).det *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')).det * (Matrix.of fun b i => c (I' b) i).det := by
  have hM : (Matrix.of fun a b => f (I a) (I' b)) = (Matrix.of fun a i => c (I a) i) *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')) * (Matrix.of fun b i => c (I' b) i)ᵀ := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc f (I a) (I' b) = ∑ i, c (I a) i * f (I₀ i) (I' b) := hl _ _
      _ = ∑ i, c (I a) i * ∑ i', c (I' b) i' * f (I₀ i) (I₀ i') :=
          Finset.sum_congr rfl fun i _ => by rw [← hr]
      _ = ∑ i', ∑ i, c (I a) i * f (I₀ i) (I₀ i') * c (I' b) i' := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

theorem w135045 {E τ κ : Type} [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
    (t₀ t₁ : τ) (ε : v115311 g τ → κ) (e e' : E) :
    v992012 (2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2)
      (v493246 t₀ t₁ ε e e') := by
  classical
  set σ := (κ × E) ⊕ (τ → E × E)
  have hw : ∀ j b t p, v992012 2 (v668546 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ))
      j b e e' t p) := by
    intro j b t p
    have h1 : v992012 2 (1 : MvPolynomial σ ℤ) := by
      simpa using (w951798 σ σ 2 0 0 0).2.2.2.1 (1 : ℤ) (by norm_num)
    have hX : ∀ v, v992012 2 (X v : MvPolynomial σ ℤ) := fun v =>
      (w951798 σ σ 1 2 (X v) 0).1 (by norm_num) ((w951798 σ σ 0 0 0 0).2.2.1 v)
    have w477127 : ∀ v v', v992012 2 (X v * X v' : MvPolynomial σ ℤ) := fun v v' =>
      (w951798 σ σ 1 1 (X v) (X v')).2.2.2.2.2.2.1 ((w951798 σ σ 0 0 0 0).2.2.1 v)
        ((w951798 σ σ 0 0 0 0).2.2.1 v')
    unfold v668546
    split_ifs
    all_goals first | exact h1 | exact (w951798 σ σ 2 0 0 0).2.1 | exact hX _ | exact w477127 _ _
  unfold v493246
  have hq : ∀ j b q, v992012 (Fintype.card τ * 2 + 1)
      ((∏ t, v668546 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) *
        X (Sum.inr q)) := by
    intro j b q
    have hp := ((w951798 σ τ 2 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun t => v668546 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t))
      fun t _ => hw j b t (q t)).2
    rw [Finset.card_univ] at hp
    exact (w951798 σ σ _ 1 _ _).2.2.2.2.2.2.1 hp ((w951798 σ σ 0 0 0 0).2.2.1 _)
  have hsq : ∀ j b, v992012 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ)
      (∑ q : τ → E × E, (∏ t, v668546 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t
        (q t)) * X (Sum.inr q)) := by
    intro j b
    have := ((w951798 σ (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun q _ => hq j b q).1
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod] at this; exact this
  have w459355 : (v922692 t₀ t₁).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have w718680 : ∀ j, v992012 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2)
      (∑ b ∈ v922692 t₀ t₁, ∑ q : τ → E × E, (∏ t, v668546 t₀ t₁
        (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) * X (Sum.inr q)) := by
    intro j
    have := ((w951798 σ Bool _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (v922692 t₀ t₁) _ fun b _ => hsq j b).1
    exact (w951798 σ σ _ _ _ 0).1 (by omega) this
  have := ((w951798 σ (Fin (g ^ 2)) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun j _ => w718680 j).1
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact (w951798 σ σ _ _ _ 0).1 (by omega) this

theorem w060488 {F E τ : Type} [Field F] [CharZero F] [Fintype E] [DecidableEq E] [Fintype τ]
    [DecidableEq τ] {g k : ℕ} (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)
    (ht₁ : (∃ t, t ≠ t₀) → t₁ ≠ t₀) (hInv : w793959) (hsym : ∀ t, (B t).IsSymm)
    (w068084 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u) (hli : LinearIndependent F B)
    (hH : Submodule.span F (Set.range H) = ⊤) (col : Fin k → τ × E) (I₀ : Fin k → E) (c : E → Fin k → F)
    (w619250 : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t)) (A₀ : Matrix (Fin k) (Fin k) F)
    (hA : ∀ i j, A₀ i j = H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2) (w271926 : A₀.det ≠ 0) (w105152 : k ≤ g)
    (hk : 0 < k) :
    ∃ p : v115311 g τ × Fin g → F, eval p (Matrix.of fun i i' => v489398 H B t₀ t₁ (I₀ i) (I₀ i')).det ≠ 0 := by
  classical
  set w808137 : τ → Matrix (Fin k) (Fin k) F := fun t => Matrix.of fun i i' => H (I₀ i) ⬝ᵥ B t *ᵥ H (I₀ i') with w287275
  have w010466 : ∀ t, (w808137 t).IsSymm := fun t => by
    show (w808137 t)ᵀ = w808137 t
    exact Matrix.ext fun i i' => by simp [w287275, w068084 t (H (I₀ i'))]
  have w441061 : ∀ x : Fin k → F, (∀ t, w808137 t *ᵥ x = 0) → x = 0 := by
    intro x hx
    set y : Fin g → F := ∑ i', x i' • H (I₀ i') with hy
    have hy1 : ∀ t i, H (I₀ i) ⬝ᵥ B t *ᵥ y = 0 := by
      intro t i
      have := congrFun (hx t) i
      simp only [w287275, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [hy, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun i' _ => by simp only [dotProduct, mulVec]; ring
    have hy2 : ∀ t, B t *ᵥ y = 0 := fun t => w581325 H hH _ fun e => by
      rw [dotProduct_comm, dotProduct_mulVec, w619250, sum_dotProduct]
      simp only [smul_dotProduct, ← dotProduct_mulVec, hy1, smul_eq_mul, mul_zero, Finset.sum_const_zero]
    apply Matrix.eq_zero_of_vecMul_eq_zero w271926
    funext j
    have h0 : y ⬝ᵥ B (col j).1 *ᵥ H (col j).2 = 0 := by rw [w068084, hy2, dotProduct_zero]
    rw [Pi.zero_apply, ← h0, hy, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    show ∑ i, x i * A₀ i j = ∑ i, x i * (H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2)
    simp only [hA]
  have w854134 : Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) =
      ⊤ := by
    by_contra w713276
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr w713276)
    apply hφ
    have hδ : ∀ t, φ (fun j => if t = j then 1 else 0) = 0 := by
      have w895817 : ∑ t, φ (fun j => if t = j then 1 else 0) • B t = 0 := by
        refine Matrix.ext fun a b => ?_
        have hm := hle (Submodule.subset_span ⟨(Pi.single a 1, Pi.single b 1), rfl⟩)
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hm
        simpa [Matrix.sum_apply, mul_comm] using hm
      intro t
      exact linearIndependent_iff'.mp hli Finset.univ _ w895817 t (Finset.mem_univ t)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [hδ]
  set w678060 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det
    with w238798
  set w033865 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (X t).2
      else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det with w610600
  let pt : (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) → (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) →
      v115311 g τ × Fin g → F := fun w786757 w698149 v =>
    (if v.1.2.2.2 then (if v.1.2.1 then w698149 v.1.1 v.1.2.2.1 else w786757 v.1.1 v.1.2.2.1).2
      else (if v.1.2.1 then w698149 v.1.1 v.1.2.2.1 else w786757 v.1.1 v.1.2.2.1).1) v.2
  have hα : ∀ w786757 w698149 j i i', eval (pt w786757 w698149) (Matrix.of fun s t => w697876 H B t₀ t₁ j false (I₀ i) (I₀ i') t s).det =
      w678060 (w786757 j) i i' := by
    intro w786757 w698149 j i i'
    rw [RingHom.map_det]; simp only [w238798, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [w341956, pt]
  have hβ : ∀ w786757 w698149 j i i', eval (pt w786757 w698149) (Matrix.of fun s t => w697876 H B t₀ t₁ j true (I₀ i) (I₀ i') t s).det =
      w033865 (w698149 j) i i' := by
    intro w786757 w698149 j i i'
    rw [RingHom.map_det]; simp only [w610600, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [w341956, pt]
  have w428092 : ∀ w786757 w698149, (eval (pt w786757 w698149)).mapMatrix (Matrix.of fun i i' => v489398 H B t₀ t₁ (I₀ i) (I₀ i')) =
      ∑ j, (w678060 (w786757 j) + if t₁ = t₀ then 0 else w033865 (w698149 j)) := fun w786757 w698149 => Matrix.ext fun i i' => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply]
    unfold v489398; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    by_cases h : t₁ = t₀
    · rw [show v922692 t₀ t₁ = {false} from if_pos h, Finset.sum_singleton, hα]
      simp [h]
    · rw [show v922692 t₀ t₁ = Finset.univ from if_neg h, Fintype.sum_bool, hα, hβ]
      rw [if_neg h, Matrix.add_apply, add_comm]
  obtain ⟨w047007, hmem, w557112⟩ := hInv F τ k w808137 w010466 w441061
  by_cases w713276 : t₁ = t₀
  · have w264725 : ∀ t, t = t₀ := fun t => by_contra fun h => (ht₁ ⟨t, h⟩) w713276
    letI : Unique τ := ⟨⟨t₀⟩, w264725⟩
    have w734027 : ∀ X, w678060 X = w808137 t₀ := fun X => Matrix.ext fun i i' => by
      simp [w238798, w287275, Matrix.det_unique, w264725 default]
    have w187176 : w047007 ∈ Submodule.span F {w808137 t₀} := by
      refine (Submodule.span_le.mpr ?_) hmem
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · rw [w264725 t]; exact Submodule.subset_span rfl
      · rw [w264725 t, w264725 t', sub_self]; exact Submodule.zero_mem _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp w187176
    have hb : (w808137 t₀).det ≠ 0 := by intro h0; apply w557112; rw [← ha, Matrix.det_smul, h0, mul_zero]
    refine ⟨pt (fun _ _ => 0) (fun _ _ => 0), ?_⟩
    have hm := w428092 (fun _ _ => 0) (fun _ _ => 0)
    rw [RingHom.map_det]
    erw [hm]
    simp only [w713276, if_true, add_zero, w734027, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul F, Matrix.det_smul]
    have hg : (g : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by simpa using pow_ne_zero 2 hg)) hb
  · have w327511 : w678060 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [w238798, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₁ fun s => by simp [w713276]
    have w419629 : w033865 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [w610600, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₀ fun s => by simp
    set U : Set (Matrix (Fin k) (Fin k) F) := {M | ∃ X Y, M = w678060 X + w033865 Y} with hU
    have hle : Submodule.span F (Set.range w808137 ∪ {N | ∃ t t' C, N = w808137 t * C * w808137 t' - w808137 t' * C * w808137 t}) ≤
        Submodule.span F U := by
      rw [Submodule.span_le]
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · refine Submodule.span_mono ?_ (w799893 F τ g k B (fun i => H (I₀ i)) t₀ w854134 t)
        rintro _ ⟨X, rfl⟩; exact ⟨X, fun _ => 0, by rw [w419629, add_zero]⟩
      · refine Submodule.span_mono ?_
          (w535876 F τ g k B (fun i => H (I₀ i)) t₀ t₁ (Ne.symm w713276) hsym w854134 t t' C)
        rintro _ ⟨Y, rfl⟩; exact ⟨fun _ => 0, Y, by rw [w327511, zero_add]⟩
    have hdim : Module.finrank F (Matrix (Fin k) (Fin k) F) ≤ g ^ 2 := by
      have := Nat.mul_le_mul w105152 w105152
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]; nlinarith [this]
    have w387345 : ∀ (a : F) M, M ∈ U → a • M ∈ U := by
      rintro a _ ⟨X, Y, rfl⟩
      refine ⟨Function.update X t₁ (a • (X t₁).1, (X t₁).2), Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2), ?_⟩
      rw [smul_add]
      congr 1
      · refine Matrix.ext fun i i' => ?_
        simp only [w238798, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := w993472 t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else
            (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht]) (fun s => by simp [w713276, smul_dotProduct])
        simpa using this.symm
      · refine Matrix.ext fun i i' => ?_
        simp only [w610600, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := w993472 t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Y t).2 else if t = t₁ then
            H (I₀ i') ⬝ᵥ B s *ᵥ (Y t).2 else (Y t).1 ⬝ᵥ B s *ᵥ (Y t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht, ht])
          (fun s => by simp [w713276, mulVec_smul, dotProduct_smul])
        simpa using this.symm
    have w362238 : (0 : Matrix (Fin k) (Fin k) F) ∈ U := ⟨fun _ => 0, fun _ => 0, by rw [w327511, w419629, add_zero]⟩
    obtain ⟨u, hu, hsum⟩ := w455986 F _ U (g ^ 2) hdim w362238 w387345 w047007 (hle hmem)
    have hu' : ∀ j, ∃ X Y, u j = w678060 X + w033865 Y := fun j => hu j
    choose w786757 w698149 w372480 using hu'
    refine ⟨pt w786757 w698149, ?_⟩
    have hm := w428092 w786757 w698149
    rw [RingHom.map_det]
    erw [hm]
    simp only [w713276, if_false]
    have hs : ∑ j, (w678060 (w786757 j) + w033865 (w698149 j)) = w047007 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun j _ => (w372480 j).symm
    rw [hs]; exact w557112

end w204743

open w204743 in
public theorem w303980 : w204743 := by
  intro hInv G G' hG s g k E τ F _ _ _ _ _ _ H B col hs hsym hli hH N hrank
  classical
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  have hN : ∀ e q, N e q = H e ⬝ᵥ B q.1 *ᵥ H q.2 := fun _ _ => rfl
  have w068084 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u := fun t u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hsym t).eq, dotProduct_comm]
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0
      have hz : ∀ e q, N e q = 0 := fun e q => by
        have := congrFun (hrank.2 ![q]) ![e]
        simpa [w368697, Matrix.det_fin_one] using this
      apply hli.ne_zero t₀
      have w573381 : ∀ e', B t₀ *ᵥ H e' = 0 := fun e' => w581325 H hH _ fun e => by
        rw [dotProduct_comm]; exact hz e (t₀, e')
      have w908846 : ∀ a, B t₀ a = 0 := fun a => w581325 H hH _ fun e' => by
        have := congrFun (w573381 e') a; simpa [mulVec] using this
      exact Matrix.ext fun a b => by simpa using congrFun (w908846 a) b
    · exact h0
  have hng : Fintype.card τ ≤ g ^ 2 := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix, Module.finrank_self, sq] using this
  obtain ⟨I₀, hA, c, hc⟩ := w596808 E (τ × E) F k N col hrank
  set A₀ : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => N (I₀ i) (col j) with hA₀
  have w271926 : A₀.det ≠ 0 := hA
  have w105152 : k ≤ g := by
    have hmul : A₀ = (Matrix.of fun i a => H (I₀ i) a) *
        (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F) := by
      refine Matrix.ext fun i j => ?_; simp [hA₀, hN, Matrix.mul_apply, dotProduct]
    have h1 := Matrix.rank_of_isUnit A₀ ((Matrix.isUnit_iff_isUnit_det A₀).mpr (isUnit_iff_ne_zero.mpr w271926))
    have h2 := Matrix.rank_mul_le_right (Matrix.of fun i a => H (I₀ i) a)
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    have h3 := Matrix.rank_le_card_height
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    rw [← hmul, h1] at h2; simp at h2 h3; omega
  have w619250 : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t) := fun e t => by
    have := w581325 H hH (H e ᵥ* B t - ∑ i, c e i • (H (I₀ i) ᵥ* B t)) fun a => by
      rw [sub_dotProduct, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
      rw [sub_eq_zero]; exact hc e (t, a)
    exact sub_eq_zero.mp this
  have hleft : ∀ e t a, H e ⬝ᵥ B t *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B t *ᵥ H a) := fun e t a => hc e (t, a)
  have hright : ∀ e t a, H a ⬝ᵥ B t *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B t *ᵥ H (I₀ i)) := fun e t a => by
    rw [w068084 t (H a), hleft]; exact Finset.sum_congr rfl fun i _ => by rw [w068084 t (H (I₀ i))]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : τ, (∃ t, t ≠ t₀) → t₁ ≠ t₀ := by
    by_cases h : ∃ t, t ≠ t₀
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨t₀, fun h' => absurd h' h⟩
  have w568858 : Fintype.card (v115311 g τ) ≤ Fintype.card (Fin (4 * g ^ 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := Nat.mul_le_mul_left (g ^ 2) hng
    nlinarith [this]
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le w568858
  set M₀ : Matrix (Fin k) (Fin k) (MvPolynomial (v115311 g τ × Fin g) F) :=
    Matrix.of fun i i' => v489398 H B t₀ t₁ (I₀ i) (I₀ i') with w140021
  set w280407 := C ((A₀.det)⁻¹ ^ 2) * M₀.det with w341983
  have w159613 : ∀ I, w368697 N col I = (Matrix.of fun a i => c (I a) i).det * A₀.det := fun I => by
    rw [← Matrix.det_mul]; unfold w368697; congr 1
    refine Matrix.ext fun a j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, hA₀]; rw [hc]
  have w213727 : ∀ I : Fin k → E, (Matrix.of fun a i => (C (c (I a) i) : MvPolynomial (v115311 g τ × Fin g) F)).det =
      C (Matrix.of fun a i => c (I a) i).det := fun I => by rw [RingHom.map_det]; rfl
  have key : ∀ I I', C (w368697 N col I * w368697 N col I') * w280407 =
      (Matrix.of fun a b => v489398 H B t₀ t₁ (I a) (I' b)).det := fun I I' => by
    rw [w934263 (v489398 H B t₀ t₁) I₀ (fun e i => C (c e i))
      (fun e e' => w326842 H B t₀ t₁ I₀ c hleft w619250 e e')
      (fun e e' => w808410 H B t₀ t₁ I₀ c hright w619250 e e') I I']
    beta_reduce
    rw [w213727, w213727, w341983, w159613, w159613]
    have hs : (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
        (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det := by
      rw [show (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
          (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det *
            (A₀.det * (A₀.det)⁻¹) ^ 2 by ring, mul_inv_cancel₀ w271926, one_pow, mul_one]
    rw [← mul_assoc, ← map_mul, hs, map_mul, w140021]; ring
  refine ⟨hk, rename (Prod.map ε id) w280407, ?_, ?_, fun I I' m => ?_⟩
  · intro h0
    have hinj : Function.Injective (Prod.map ε (id : Fin g → Fin g)) := ε.injective.prodMap Function.injective_id
    have w658518 : w280407 = 0 := rename_injective _ hinj (h0.trans (map_zero _).symm)
    obtain ⟨p, hp⟩ : ∃ p, eval p M₀.det ≠ 0 :=
      w060488 H B t₀ t₁ ht₁ hInv hsym w068084 hli hH col I₀ c w619250 A₀ (fun i j => rfl) w271926 w105152 hk
    apply hp
    have := congrArg (eval p) w658518
    rw [w341983, map_mul, eval_C, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (inv_ne_zero w271926))
  · have h1 : M₀.det.IsHomogeneous (∑ _i : Fin k, (2 * Fintype.card τ - 2)) :=
      w469991 _ _ fun i i' => w438584 H B t₀ t₁ _ _
    have h2 := (isHomogeneous_C (v115311 g τ × Fin g) ((A₀.det)⁻¹ ^ 2)).mul h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add] at h2
    convert h2.rename_isHomogeneous (f := Prod.map ε id) using 1
    exact Nat.mul_comm _ _
  · refine ⟨(sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)
      (Matrix.of fun a b => v493246 t₀ t₁ ε (I a) (I' b)).det).coeff m, ?_, ?_, ?_⟩
    · have := w078959.det ((sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)).toRingHom.mapMatrix
        (Matrix.of fun a b => v493246 t₀ t₁ ε (I a) (I' b))) fun a b => w756038 t₀ t₁ ε _ _
      rw [← RingHom.map_det] at this
      simpa using this m
    · have w557112 := (w951798 ((Fin (4 * g ^ 4) × E) ⊕ (τ → E × E)) (Fin k) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun a b => v493246 t₀ t₁ ε (I a) (I' b)) fun a b => w135045 t₀ t₁ ε (I a) (I' b)
      have w734129 := (w951798 (Fin (4 * g ^ 4) × E) (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ w557112 m
      refine (w951798 (τ → E × E) (τ → E × E) _ _ _ 0).1 ?_ w734129
      rw [Fintype.card_fin]
      have w779249 := hG.1
      have hE : Fintype.card E ≤ G^[0] s := by simp; omega
      have hg0 : g ≤ G^[0] s := by simp; omega
      have w004449 := w779249.v904578 hE hE
      have hgg := w779249.v904578 hg0 hg0
      have hn1 : Fintype.card τ ≤ G^[0 + 1] s := hng.trans (by rw [sq]; exact hgg)
      have w462571 := w779249.v049081 w004449 hn1
      have h3 : ∀ x, x ≤ G^[2] s → x ≤ G^[3] s := fun x hx => w779249.up hx (by norm_num)
      have hX1 := w779249.w001703 s
      have w600165 := h3 _ w462571
      have hn3 := h3 _ (w779249.up hn1 (by norm_num))
      have hg3 := h3 _ (w779249.up (show g ^ 2 ≤ G^[0 + 1] s by rw [sq]; exact hgg) (by norm_num))
      have w809222 : k ≤ G^[3] s := w105152.trans ((show g ≤ s by omega).trans (w779249.w016201 3 s))
      have w911673 : 6 * G^[3] s ≤ G^[3] s * G^[3] s := Nat.mul_le_mul_right _ (by omega)
      have hsum : 2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2 + k ≤
          G^[3] s * G^[3] s := by omega
      have w477127 := w779249.v904578 (le_refl (G^[3] s)) (le_refl (G^[3] s))
      have w804805 := w779249.v904578 (w779249.up (le_refl (G^[3] s)) (by norm_num : 3 ≤ 3 + 1)) w477127
      exact hG.le ((Nat.mul_le_mul w809222 hsum).trans w804805) (by norm_num)
    · have hsub : (fun q : Fin (4 * g ^ 4) × Fin g => ∑ e, C (H e q.2) * X (q.1, e)) ∘ Prod.map ε id =
          w824519 (κ := Fin (4 * g ^ 4)) H ε := rfl
      rw [← coeff_C_mul, aeval_rename, hsub]
      have h2 : C (w368697 N col I * w368697 N col I') * aeval (w824519 H ε) w280407 =
          aeval (w824519 H ε) (C (w368697 N col I * w368697 N col I') * w280407) := by
        simp only [map_mul, aeval_C, algebraMap_eq]
      rw [h2, key, AlgHom.map_det]
      have h3 : (aeval (w824519 H ε)).mapMatrix (Matrix.of fun a b => v489398 H B t₀ t₁ (I a) (I' b)) =
          (w689550 H B).mapMatrix (Matrix.of fun a b => v493246 t₀ t₁ ε (I a) (I' b)) :=
        Matrix.ext fun a b => by
          rw [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.of_apply,
            Matrix.of_apply, w077712]
      rw [h3, ← RingHom.map_det]
      simp only [w689550, RingHom.comp_apply, coeff_map]
      rfl

end w439130.w611278.w960669
