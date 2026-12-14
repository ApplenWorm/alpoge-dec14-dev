import P.M28496
import P.M70342

set_option autoImplicit false
namespace w581521.w441269.T
open Matrix Finset w581521.LT.R
attribute [-simp] zsmul_eq_mul
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {𝓜 : Set (w719592 r)} {u v μ b : w719592 r} {I : Finset (Fin r)} {j : Fin r}

structure w053045 (A : Matrix (Fin r) (Fin r) ℤ) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : w719592 r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : v542655 A univ
abbrev v327689 (A : Matrix (Fin r) (Fin r) ℤ) (μ : w719592 r) : Prop := ∀ v, w816339 A univ v → |v ⬝ᵥ μ| ≤ 1
abbrev w056596 (A : Matrix (Fin r) (Fin r) ℤ) (μ μ' : w719592 r) : Prop := ∃ v, μ - μ' = A *ᵥ v
def w442759 (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (w719592 r)) : Prop := ∃ (e : Fin r ≃ Fin r) (f : w719592 r → w719592 r),
  (∀ μ ∈ 𝓜, w056596 (A.submatrix e e) (μ ∘ e) (f μ)) ∧ w189047 (A.submatrix e e) (f '' 𝓜)
theorem w763032 (F : Set (w719592 r)) (c : ∀ μ ∈ 𝓜, ∃ y ∈ F, w056596 A μ y) (t : ∀ 𝓝 ⊆ F, (∀ μ ∈ 𝓜, ∃ y ∈ 𝓝, w056596 A μ y) → w189047 A 𝓝) : w442759 A 𝓜 := by
  choose! f a c using c
  exact ⟨.refl _, f, c, t _ (Set.image_subset_iff.2 a) fun μ m => ⟨_, ⟨μ, m, rfl⟩, c μ m⟩⟩
theorem w200422 (e : Fin r ≃ Fin r) (h : w442759 (A.submatrix e e) ((· ∘ e) '' 𝓜)) : w442759 A 𝓜 :=
  let ⟨e', f, a, t⟩ := h; ⟨e'.trans e, fun μ => f (μ ∘ e), fun μ m => a _ ⟨μ, m, rfl⟩, Set.image_image f (· ∘ e) 𝓜 ▸ t⟩
theorem w182967 (h : v ⬝ᵥ A *ᵥ v = 2) : w816339 A univ v := ⟨h, fun i n => (n (mem_univ i)).elim⟩
theorem w321201 (e : Fin r ≃ Fin r) (v : w719592 r) : v ⬝ᵥ A.submatrix e e *ᵥ v = (v ∘ e.symm) ⬝ᵥ A *ᵥ (v ∘ e.symm) := by
  rw [submatrix_mulVec_equiv, comp_equiv_symm_dotProduct]
theorem v327689.v382633 (h : v327689 A μ) (e : Fin r ≃ Fin r) : v327689 (A.submatrix e e) (μ ∘ e) := fun v a =>
  comp_equiv_symm_dotProduct v μ e ▸ h _ (w182967 (w321201 e v ▸ a.1))
theorem w285577 (m : j ∈ I) (h : ∀ i ∉ I, v i = 0) : w875373 (I.erase j) v = v j :=
  sum_eq_single_of_mem j (by simp) fun i a d => h i (by simpa [d] using a)
theorem v113546 {n : ℕ} {g : Fin n → Fin r} (h : A.submatrix g g = CartanMatrix.A n) (l : 2 ≤ n) : v542655 A (univ.image g) := by
  have e : ∀ a b, A (g a) (g b) = CartanMatrix.A n a b := congrFun₂ h
  have i : Function.Injective g := fun a b q => by_contra fun d => by
    have := (e a a).symm.trans ((congrArg (A (g a)) q).trans (e a b))
    simp only [CartanMatrix.A, of_apply, d, if_true, if_false] at this
    split_ifs at this <;> omega
  refine ⟨by rwa [card_image_of_injective _ i, card_fin], fun S s ⟨x, m⟩ c => s.antisymm (image_subset_iff.2 fun k _ => ?_)⟩
  obtain ⟨a, -, rfl⟩ := mem_image.1 (s m)
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : ∀ k, g k ∈ S ↔ g 0 ∈ S := fun k => by
    induction k using Fin.induction with
    | zero => rfl
    | succ k q => exact Iff.trans ⟨fun p => c _ p _ (by simp) (by simp [e, CartanMatrix.A, Fin.ext_iff]),
        fun p => c _ p _ (by simp) (by simp [e, CartanMatrix.A, Fin.ext_iff])⟩ q
  exact (this k).2 ((this a).1 m)
namespace w053045
variable (h : w053045 A)
include h
theorem v382633 (e : Fin r ≃ Fin r) : w053045 (A.submatrix e e) := ⟨congrArg (submatrix · e e) h.sym, fun _ => h.two _,
  fun _ _ d => h.neg _ _ (e.injective.ne d), fun v z => w321201 e v ▸ h.pos _ fun q => z (funext fun i => by simpa using congrFun q (e i)),
  h.con.1, fun S _ n c => eq_univ_of_forall fun i => by
    simpa using (h.con.2 (S.map e.toEmbedding) (subset_univ _) n.map fun a m b _ z => by
      simpa using c (e.symm a) (by simpa using m) (e.symm b) (mem_univ _) (by simpa using z)).ge (mem_univ (e i))⟩
theorem w685942 (u v : w719592 r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, ← mulVec_transpose, h.sym, dotProduct_comm]
theorem v728589 (a c : ℤ) (u v : w719592 r) : (a • u - c • v) ⬝ᵥ A *ᵥ (a • u - c • v) =
    a * a * u ⬝ᵥ A *ᵥ u - 2 * a * c * u ⬝ᵥ A *ᵥ v + c * c * v ⬝ᵥ A *ᵥ v := by
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, h.w685942 v u]; ring
theorem o153732 (v : w719592 r) : 0 ≤ v ⬝ᵥ A *ᵥ v := (eq_or_ne v 0).elim (fun z => by simp [z]) fun z => (h.pos v z).le
theorem m768693 {t : ℤ} (p : 0 < t) (a : A *ᵥ v = t • μ) (l : v ⬝ᵥ μ < 2 * t) : v327689 A μ := fun u c => by
  have := h.o153732 ((t * u ⬝ᵥ μ) • u - (2 : ℤ) • v)
  rw [h.v728589, c.1, a, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  have : u ⬝ᵥ μ * u ⬝ᵥ μ < 4 := by
    by_contra
    nlinarith [mul_pos p p]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
theorem w629070 (a : v ⬝ᵥ A *ᵥ v = 2) (c : b ⬝ᵥ A *ᵥ b = 2) (n : v ⬝ᵥ μ ≠ 0) (z : b ⬝ᵥ μ = 0) : |v ⬝ᵥ A *ᵥ b| ≤ 1 := by
  have q := fun s : ℤ => (h.pos _ fun o => n (by simpa [z] using congrArg (· ⬝ᵥ μ) o)).trans_eq (h.v728589 1 s v b)
  have := q 1; have := q (-1)
  rw [abs_le]; omega
theorem v479243 (a : ∀ i ∉ I, v i = 0) (c : ∀ i ∈ I, (A *ᵥ v) i = 0) : v = 0 := by_contra fun n => (h.pos v n).ne'
  (sum_eq_zero fun i _ => mul_eq_zero.2 ((em (i ∈ I)).symm.imp (a i) (c i)))
theorem w554853 {W : w719592 r → w719592 r → Prop} (a : ∀ x, W x x) (l : ∀ x y i, W (x - A *ᵥ Pi.single i (x i)) y → W x y)
    (c : ∀ x y i, W x (y - A *ᵥ Pi.single i (y i)) → W x y) {x y : w719592 r} (p : v327689 A x) (q : v327689 A y) (e : w056596 A x y) : W x y := by
  obtain ⟨v, e⟩ := e
  have o : ∀ i, (Pi.single i 1 : w719592 r) ⬝ᵥ A *ᵥ Pi.single i 1 = 2 := fun i => by simp [h.two]
  have w785338 : ∀ x i, v327689 A x → v327689 A (x - A *ᵥ Pi.single i (x i)) := fun x i p u m => by
    convert p _ (w182967 ((h.v728589 1 (u ⬝ᵥ A *ᵥ Pi.single i 1) u (Pi.single i 1)).trans (by rw [m.1, o]; ring))) using 2
    simp [h.w685942 u, -mulVec_single, mul_comm]
  induction n : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing x y v with | _ n ih =>
  rcases eq_or_ne v 0 with rfl | z
  · exact sub_eq_zero.1 (e.trans (mulVec_zero _)) ▸ a x
  obtain ⟨i, -, k⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (x i - y i))
    (sum_const_zero.trans_lt (e ▸ h.pos v z :))
  have sh : ∀ t, (v i - t).natAbs < (v i).natAbs → ∑ k, ((v - Pi.single i t : w719592 r) k).natAbs < ∑ k, (v k).natAbs := fun t l =>
    sum_lt_sum (fun k _ => by
      rcases eq_or_ne k i with rfl | d
      · simpa using l.le
      simp [d]) ⟨i, mem_univ _, by simpa using l⟩
  rw [n] at sh
  have p' := p _ (w182967 (o i))
  have q' := q _ (w182967 (o i))
  simp only [single_dotProduct, one_mul, abs_le, mul_pos_iff] at p' q' k
  by_cases s : (v i - x i).natAbs < (v i).natAbs
  · exact l _ _ i (ih _ (sh _ s) (w785338 x i p) q _ (by rw [mulVec_sub, ← e]; abel) rfl)
  exact c _ _ i (ih _ (sh (-y i) (by omega)) p (w785338 y i q) _ (by rw [mulVec_sub, ← e, Pi.single_neg, mulVec_neg]; abel) rfl)
theorem nz (p : v327689 A μ) (e : w056596 A μ 0) : μ = 0 := by
  have : ∀ x i, x - A *ᵥ Pi.single i (x i) = 0 ↔ x = 0 := fun x i => ⟨fun z => by
    have : x i = 0 := by have := congrFun z i; simp [h.two] at this; omega
    simpa [this] using z, fun z => by simp [z]⟩
  exact (h.w554853 (W := fun x y => x = 0 ↔ y = 0) (fun _ => .rfl) (fun x _ i => (this x i).symm.trans) (fun _ y i a => a.trans (this y i))
    p (fun _ _ => by simp) e).2 rfl
theorem triv (c : v542655 A I) (n : ∃ μ ∈ 𝓜, ∃ j ∈ I, μ j ≠ 0) : w873598 A 𝓜 I (fun _ => I) ∅ :=
  ⟨fun _ => ⟨subset_rfl, c⟩, by simp, fun _ _ _ _ a _ _ => a, fun v _ _ a _ _ => ⟨0, by
    rw [w875373, sum_eq_zero fun i m => a.2 i (mem_compl.1 m)]; exact .zero⟩, fun _ => n.imp fun μ m => ⟨m.1, m.2, fun u u' a a' q => by
    rw [sub_eq_zero.1 (h.v479243 (v := u - u') (I := I) (fun i k => by simp [a.elim (congrFun · i) (·.2 i k), a'.elim (congrFun · i) (·.2 i k)])
      fun i k => by simp [mulVec_sub, q i k])]⟩⟩
theorem w139522 {t : ℤ} (a : ∀ i ∉ I, b i = 0) (c : ∀ i ∈ I, (A *ᵥ b) i = (Pi.single j t : w719592 r) i) {u' : w719592 r} (p : ∀ i ∉ I, u i = 0)
    (p' : ∀ i ∉ I, u' i = 0) (q : ∀ i ∈ I.erase j, (A *ᵥ u) i = (A *ᵥ u') i) : ∃ s : ℤ, t • (u - u') = s • b :=
  ⟨(A *ᵥ (u - u')) j, sub_eq_zero.1 (h.v479243 (I := I) (fun i k => by
    simp [a i k, p i k, p' i k]) fun i k => by
    rcases eq_or_ne i j with rfl | d
    · simp [mulVec_sub, mulVec_smul, c i k, mul_comm]
    simp [mulVec_sub, mulVec_smul, c i k, d, q i (mem_erase.2 ⟨d, k⟩)])⟩
end w053045
instance : Decidable (v542655 A I) := (fun a : Fin r → Fin r → ℤ =>
  (inferInstance : Decidable (2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, a i j ≠ 0 → j ∈ S) → S = I))) A
def w408743 (a : Fin r → Fin r → ℤ) (col : Finset (Fin r)) : Prop := ∀ i j, i ≠ j → a i j ≠ 0 → (i ∈ col ↔ j ∉ col)
instance : Decidable (w408743 A I) := (fun a : Fin r → Fin r → ℤ => (by unfold w408743; infer_instance : Decidable (w408743 a I))) A
def w205455 (A : Matrix (Fin r) (Fin r) ℤ) (μ : w719592 r) (I : Finset (Fin r)) (j : Fin r) (β : Finset (w719592 r)) (θ : w719592 r) : Prop :=
  j ∈ I ∧ (∃ i ∈ I.erase j, μ i ≠ 0) ∧ v542655 A (I.erase j) ∧
    (∀ b ∈ β, w816339 A I b ∧ b ⬝ᵥ μ = 0 ∧ Odd (b j) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0) ∧
    (∀ i ∈ I, (A *ᵥ ∑ b ∈ β, b) i = (Pi.single j 2 : w719592 r) i) ∧ (#β ≤ 3 ∨ θ ⬝ᵥ A *ᵥ θ = 2 ∧ ∑ b ∈ β, b = (2 : ℤ) • θ)
theorem w053045.v451400 (h : w053045 A) {β : Finset (w719592 r)} {θ : w719592 r} (p : w205455 A μ I j β θ) (m : 𝓜 ⊆ {0, μ, -μ}) (n : ∃ x ∈ 𝓜, x ≠ 0) :
    w873598 A 𝓜 I (fun _ => I.erase j) β := by
  obtain ⟨p1, ⟨o, w802905, w538570⟩, p2, w042049, w182631, w682313⟩ := p
  have z : ∀ v, v ⬝ᵥ μ = 0 → ∀ x ∈ 𝓜, v ⬝ᵥ x = 0 := fun v a x k => by rcases m k with rfl | rfl | rfl <;> simp [a]
  have s0 : (∑ b ∈ β, b) ⬝ᵥ μ = 0 := by rw [sum_dotProduct, sum_eq_zero fun b a => (w042049 b a).2.1]
  have s : ∀ v, w816339 A I v → v ⬝ᵥ A *ᵥ ∑ b ∈ β, b = v j * 2 := fun v a => (sum_congr rfl fun i _ => (em (i ∈ I)).elim
    (fun k => by rw [w182631 i k]) fun k => by simp [a.2 i k]).trans (dotProduct_single v 2 j)
  refine ⟨fun _ => ⟨erase_subset _ _, p2⟩, fun b a => ⟨(w042049 b a).1, z b (w042049 b a).2.1, fun _ => w285577 p1 (w042049 b a).1.2 ▸ (w042049 b a).2.2.1,
    (w042049 b a).2.2.2⟩, fun _ v x k a d e => ⟨a.1, fun i q => (eq_or_ne i j).elim (fun q => ?_) fun d => a.2 i fun k => q (mem_erase.2 ⟨d, k⟩)⟩,
    fun v x _ a _ e => ⟨0, ?_⟩, fun _ => n.imp fun x k => ⟨k.1, ⟨o, w802905, ?_⟩, fun u u' a a' q => ?_⟩⟩
  · have d := mt (z v · x k) d
    have := s v a
    rw [w285577 p1 a.2, Int.even_iff] at e
    subst q
    rcases w682313 with l | ⟨l, l'⟩
    · have q := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul β _ 1 fun b k => h.w629070 a.1 (w042049 b k).1.1 d (w042049 b k).2.1)
      rw [← dotProduct_sum, ← mulVec_sum, this, nsmul_eq_mul, abs_le] at q
      omega
    have q := abs_le.1 (h.w629070 a.1 l d (by simpa [l'] using s0))
    rw [l', mulVec_smul, dotProduct_smul, smul_eq_mul] at this
    omega
  · have := s v a
    rw [mulVec_sum, dotProduct_sum, sum_eq_zero e] at this
    exact w285577 p1 a.2 ▸ ⟨0, by omega⟩
  · rcases m k.1 with rfl | rfl | rfl
    exacts [(k.2 rfl).elim, w538570, neg_ne_zero.2 w538570]
  obtain ⟨c, q⟩ := h.w139522 (fun i k => (Finset.sum_apply _ _ _).trans (sum_eq_zero fun b a => (w042049 b a).1.2 i k)) w182631
    (fun i k => a.elim (congrFun · i) (·.2 i k)) (fun i k => a'.elim (congrFun · i) (·.2 i k)) q
  simpa [z _ s0 x k.1, sub_eq_zero] using congrArg (· ⬝ᵥ x) q
def w152852 (A : Matrix (Fin r) (Fin r) ℤ) (μ ϖ : w719592 r) (s : Finset (w719592 r)) (col I : Finset (Fin r)) (β : Finset (w719592 r)) {n : ℕ}
    (g : Fin (n + 2) → Fin r) (k : ℤ) : Prop :=
  (0 ∈ s ∧ ϖ ≠ 0) ∧ (∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s) ∧ (∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1) ∧
  (∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1) ∧ w408743 A col ∧
  (∀ m ∈ s, Even (w875373 I m + 0) → m ⬝ᵥ μ = k ∨ m ⬝ᵥ μ = k + 1) ∧ 0 < #{m ∈ s | Even (w875373 I m + 0) ∧ wt A ϖ m (g 0) = 1} ∧
  (2 * #{m ∈ s | Even (w875373 I m + 0)} ≠ #s ∨ ∀ m ∈ s, ∃ b ∈ β, b ⬝ᵥ wt A ϖ m ≠ 0) ∧
  (A.submatrix g g = CartanMatrix.A (n + 2) ∧ ∀ i, g i ∈ I) ∧ Std A ϖ g 0 0 ∧
  (∀ m ∈ s, ∀ m' ∈ s, ¬ Even (w875373 I m + w875373 I m') → ∃ j ∈ I, wt A ϖ m j ≠ wt A ϖ m' j) ∧
  ∀ m ∈ s, Even (w875373 I m + 0) → Std A ϖ g 0 m → m ⬝ᵥ μ = 0
theorem w053045.w075877 (h : w053045 A) {ϖ θ : w719592 r} {s β β' : Finset (w719592 r)} {col : Finset (Fin r)} {n : ℕ} {g : Fin (n + 2) → Fin r} {k : ℤ}
    (f : w152852 A μ ϖ s col (univ.erase j) β g k) (p : w205455 A μ univ j β θ) (q : v327689 A μ) (m : 𝓜 ⊆ {0, μ, -μ}) (z : ∃ x ∈ 𝓜, x ≠ 0)
    (c : w873598 A 𝓜 (univ.erase j) (fun _ => univ.image g) β') : w189047 A 𝓜 := by
  obtain ⟨f1, f2, w207706, w816711, w337210, w182488, w544219, w075745, w769193, g1, g2, w731638⟩ := f
  refine ⟨ϖ, s, col, _, β, fun _ => 0, ⟨h.sym, h.two, h.neg, h.pos, h.con, f1, f2, w207706, w816711, w337210⟩, h.v451400 p m z, fun x a => ?_, rfl,
    ⟨g 0, _, w544219, fun _ => ⟨w769193.2 0, rfl⟩⟩, w075745.imp (⟨rfl, rfl, ·⟩) fun a m b _ _ d _ => let ⟨b, u, v⟩ := a m b; (v (d b u).1).elim,
    fun _ => ⟨_, g, β', c, ⟨w769193.1, Nat.le_add_left 2 n, w769193.2⟩, ⟨0, f1.1, by simp [w875373], g1⟩, fun m a m' b d => by_contra fun n =>
      let ⟨j, u, v⟩ := g2 m a m' b n; v (d j u), fun x a u b u' b' e e' d d' => ?_⟩⟩
  · rcases m a with rfl | rfl | rfl
    exacts [⟨fun _ _ => by simp, 0, fun _ _ _ _ => by simp⟩, ⟨q, k, fun _ => w182488⟩, ⟨fun v a => by simpa using q v a, -k - 1,
      fun _ m a b => by have := w182488 m a b; rw [dotProduct_neg]; omega⟩]
  rcases m a with rfl | rfl | rfl <;> simp [w731638 u b e d, w731638 u' b' e' d']
theorem v500975 {t : ℤ} (p : t = 2 ∨ t = 3) (a : A *ᵥ v = t • μ) {V : Matrix (Fin r) (Fin r) ℤ} (c : A * V + vecMulVec μ b = 1) (x : w719592 r) :
    ∃ y ∈ ({0, μ, -μ} : Set (w719592 r)), w056596 A x y := by
  obtain ⟨q, s, e, l⟩ : ∃ q s, b ⬝ᵥ x = q * t + s ∧ (s = 0 ∨ s = 1 ∨ s = -1) :=
    ⟨(b ⬝ᵥ x + 1) / t, (b ⬝ᵥ x + 1) % t - 1, by rcases p with rfl | rfl <;> omega⟩
  refine ⟨s • μ, by rcases l with rfl | rfl | rfl <;> simp, V *ᵥ x + q • v, ?_⟩
  nth_rw 1 [← one_mulVec x, ← c]
  rw [add_mulVec, vecMulVec_mulVec, mulVec_add, mulVec_smul, a, mulVec_mulVec, e, op_smul_eq_smul]
  module
theorem w053045.v164908 (h : w053045 A) (m : ∀ μ ∈ 𝓜, v327689 A μ) (z : ∃ x ∈ 𝓜, x ≠ 0) {𝓝 : Set (w719592 r)} (c : ∀ μ ∈ 𝓜, ∃ y ∈ 𝓝, w056596 A μ y) :
    ∃ x ∈ 𝓝, x ≠ 0 := let ⟨x, a, d⟩ := z; let ⟨y, b, e⟩ := c x a; ⟨y, b, fun o => d (h.nz (m x a) (o ▸ e))⟩
theorem w809350 (m : 𝓜 ⊆ {0, μ, -μ}) (z : ∃ x ∈ 𝓜, x ≠ 0) (a : j ∈ I ∧ μ j ≠ 0) : ∃ μ ∈ 𝓜, ∃ j ∈ I, μ j ≠ 0 :=
  z.imp fun x k => ⟨k.1, j, a.1, by rcases m k.1 with rfl | rfl | rfl; exacts [(k.2 rfl).elim, a.2, neg_ne_zero.2 a.2]⟩

end w581521.w441269.T
