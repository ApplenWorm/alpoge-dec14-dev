import P.M41489
import P.M45782
import P.M89954
import P.M43479
set_option autoImplicit false

namespace w858682.M.P
end w858682.M.P
namespace w438756.M.P
open w858682 w858682.M.P
variable [v139598]
open MvPolynomial IntermediateField w955610 w740347 w456828 w439130.V.w618655 w456828.B.Z w438756.M.K
open w456828.C (w676138)
noncomputable section
attribute [local irreducible] w456828.w731930
variable {K L F R A τ τ' : Type} [Field K] [Field L] [Field F] [CommRing R] [CommRing A] {N d g : ℕ}

def v504839 (u : w213904 (N + 1) d → R) : w387038 N R := ∑ μ : w213904 (N + 1) d with ∑ i, (μ i : ℕ) = d, monomial (v208596 μ).tail (u μ)
theorem w773095 (u : w213904 (N + 1) d → K) : w117276 (w676138 u) = v504839 u := w969861 u
theorem w991684 (φ : R →+* A) (u : w213904 (N + 1) d → R) : MvPolynomial.map φ (v504839 u) = v504839 (φ ∘ u) := by
  simp only [v504839, map_sum, map_monomial, Function.comp]
theorem w257437 (u : w213904 (N + 1) d → R) {μ : w213904 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d) : (v504839 u).coeff (v208596 μ).tail = u μ :=
  w497090 _ (fun μ : w213904 (N + 1) d => (v208596 μ).tail) u w430461 (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
theorem w297641 [Algebra R A] (u : w213904 (N + 1) d → R) (w : Fin (N + 1) → A) : aeval w (v504839 u) = eval w (v504839 (algebraMap R A ∘ u)) := by
  rw [← w991684, eval_map, aeval_def]
def up (a : w213904 (N + 1) d → τ) (b : Fin (N + 1) → τ) : MvPolynomial τ ℤ :=
  ∑ μ : w213904 (N + 1) d with ∑ i, (μ i : ℕ) = d, X (a μ) * ∏ i, X (b i) ^ (μ i.succ : ℕ)
theorem w471978 (v : τ → A) (a : w213904 (N + 1) d → τ) (b : Fin (N + 1) → τ) : aeval v (up a b) = eval (v ∘ b) (v504839 (v ∘ a)) := by
  simp only [up, v504839, map_sum, eval_monomial, map_mul, map_prod, map_pow, aeval_X]
  exact Finset.sum_congr rfl fun μ _ => by rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem w579304 (a : w213904 (N + 1) d → τ) (b : Fin (N + 1) → τ) (h : N ≤ g) (h' : d ≤ g) : v992012 (T 5 g) (up a b) := by
  refine w236634 ((w283160 τ _ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => w108574 (w034423 _) ((w283160 τ _ d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i _ =>
    w236634 ((w283160 τ τ 1 0 _ 0).2.2.2.2.2.2.2.1 (w034423 (b i)) _) ((mul_one _).trans_le (μ i.succ).is_le)).2).1 ?_
  have x : ∀ {j a}, a ≤ g → Le j (T 0 g) a := fun l => .v570375 (l.trans (w433651 0 g))
  refine w560616 4 0 (.add (.add .v952775 (.mul (.v558824 (Finset.card_fin _).le (.add (x h) .v952775)) (x h'))) (.v558824 ((Finset.card_filter_le _ _).trans_eq ?_)
    (.pow (b := N + 2) (.add (x h') (b := 1) .v952775) (.add (x h) .v952775))))
  simp
theorem w972899 {v : τ → L} {v' : τ → F} (h : w440010 v v') {x : τ' → L} {x' : τ' → F} (q : ∀ i, ∃ p q : MvPolynomial τ ℤ,
    aeval v' q ≠ 0 ∧ aeval v q * x i = aeval v p ∧ aeval v' q * x' i = aeval v' p) : w440010 x x' := fun f e => by
  obtain ⟨p, q, n, a, b⟩ : ∃ p q : MvPolynomial τ ℤ, aeval v' q ≠ 0 ∧ aeval v q * aeval x f = aeval v p ∧ aeval v' q * aeval x' f = aeval v' p := by
    clear e
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 1, by simp, by simp, by simp⟩
    | add f f' a b =>
      obtain ⟨p, q, n, a1, a2⟩ := a
      obtain ⟨p', q', n', w747348, w583709⟩ := b
      exact ⟨p * q' + p' * q, q * q', by simp [n, n'], by simp only [map_add, map_mul, ← a1, ← w747348]; ring,
        by simp only [map_add, map_mul, ← a2, ← w583709]; ring⟩
    | mul_X f i a =>
      obtain ⟨p', q', n', w747348, w583709⟩ := q i
      obtain ⟨p, q, n, a1, a2⟩ := a
      exact ⟨p * p', q * q', by simp [n, n'], by simp only [map_mul, aeval_X, ← a1, ← w747348]; ring, by simp only [map_mul, aeval_X, ← a2, ← w583709]; ring⟩
  rw [e, mul_zero] at a
  exact (mul_eq_zero.1 (b.trans (h p a.symm))).resolve_left n
theorem w799733 (ψ : MvPolynomial τ ℤ →+* A) (x : τ' → A) (f : MvPolynomial (τ' ⊕ τ) ℤ) :
    eval₂ ψ x (sumAlgEquiv ℤ τ' τ f) = aeval (Sum.elim x fun t => ψ (X t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← coe_eval₂Hom]
  | add p q a b => rw [map_add, eval₂_add, a, b, map_add]
  | mul_X p i a => rw [map_mul, eval₂_mul, a, map_mul]; rcases i with i | i <;> simp
theorem w411932 [Algebra K L] {v : τ → K} {v' : τ → F} (h : w440010 v v') (u : w213904 (N + 1) d → τ) {μ : w213904 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (o : v (u μ) = 1) {w : Fin (N + 1) → L} {w' : Fin (N + 1) → F} (G : ∀ P : w387038 N K, aeval w P = 0 → v504839 (v ∘ u) ∣ P)
    (z : eval w' (v504839 (v' ∘ u)) = 0) : w440010 (Sum.elim w (algebraMap K L ∘ v)) (Sum.elim w' v') := fun f q => by
  let ε : MvPolynomial τ ℤ →+* K := (aeval v : _ →ₐ[ℤ] K).toRingHom
  let π := Ideal.Quotient.mk (RingHom.ker ε)
  let φ : _ →+* F := Ideal.Quotient.lift (RingHom.ker ε) (aeval v' : _ →ₐ[ℤ] F).toRingHom h
  have a : ∀ t, ε.kerLift (π (X t)) = v t := fun t => aeval_X v t
  have b : ∀ t, φ (π (X t)) = v' t := fun t => aeval_X v' t
  obtain ⟨Q, c⟩ := w347792 _ K ε.kerLift N (v504839 fun m => π (X (u m))) (MvPolynomial.map π (sumAlgEquiv ℤ _ _ f)) _ ε.kerLift_injective
    ((w257437 _ e).trans (ε.kerLift_injective (by rw [a, o, map_one]))) (by
      rw [w991684, show ε.kerLift ∘ (fun m => π (X (u m))) = v ∘ u from funext fun m => a _]
      refine G _ ?_
      rw [aeval_def, eval₂_map, eval₂_map, w799733, ← q]
      exact congrArg (fun t => aeval (Sum.elim w t) f) (funext fun t => congrArg (algebraMap K L) (a t)))
  have := congrArg (eval₂ φ w') c
  rw [eval₂_map, w799733, eval₂_mul, ← eval_map, w991684, show φ ∘ (fun m => π (X (u m))) = v' ∘ u from funext fun m => b _, z, zero_mul] at this
  exact (congrArg (fun t => aeval (Sum.elim w' t) f) (funext b)).symm.trans this
theorem w237472 (a b : τ') (f : τ → τ') : ∃ Y : Option (Option τ) → τ', Y none = a ∧ Y (some none) = b ∧ ∀ l, Y (some (some l)) = f l :=
  ⟨fun o => o.elim a fun o => o.elim b f, rfl, rfl, fun _ => rfl⟩
variable [Algebra K L]
theorem w287967 {c : τ → L} (i : AlgebraicIndependent K c) (s : Set τ) {f : τ' → τ} (j : f.Injective) (h : ∀ a, f a ∉ s) :
    AlgebraicIndependent (algebraicClosure (adjoin K (c '' s)) L) (c ∘ f) :=
  (IntermediateField.algebraicIndependent_adjoin_iff.2 ((i.adjoin_of_disjoint (s := s) (t := sᶜ) disjoint_compl_right).comp
    (fun a => ⟨f a, h a⟩) fun _ _ e => j (congrArg Subtype.val e))).algebraicClosure
theorem v485831 [IsAlgClosed L] {y : Fin N → L} (i : AlgebraicIndependent K y) (u : w213904 (N + 1) d → K) {μ : w213904 (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (p : (μ 1 : ℕ) ≠ 0) (o : u μ = 1) : ∃ θ, aeval (Fin.cons θ y : Fin (N + 1) → L) (v504839 u) = 0 := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (aeval y : _ →ₐ[K] L).toRingHom i (finSuccEquiv K N (v504839 u)) fun z => by
    have := finSuccEquiv_coeff_coeff (v208596 μ).tail.tail (v504839 u) ((v208596 μ).tail 0)
    rw [Finsupp.cons_tail, w257437 _ e, o, Polynomial.coeff_eq_zero_of_degree_lt (z ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero p))] at this
    exact zero_ne_one this
  exact ⟨θ, (w497158 _ _).symm.trans h⟩
theorem v042171 (K ι : Type) [Field K] : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L) (y : ι → L), IsTranscendenceBasis K y :=
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial ι K)) (nonZeroDivisors (MvPolynomial ι K))
  ⟨AlgebraicClosure (FractionRing (MvPolynomial ι K)), _, inferInstance, _, _,
    ((IsTranscendenceBasis.mvPolynomial ι K).algebraMap_comp (A := FractionRing (MvPolynomial ι K))).algebraMap_comp⟩
variable [CharZero L]
theorem w053979 [Finite τ] {y : τ → L} (i : AlgebraicIndependent ℚ y) {x : L} (h : w854558 g y x) (m : ∀ t, ∃ a, algebraMap K L a = y t) :
    IsAlgebraic K x := by
  choose a m using m
  obtain rfl : y = algebraMap K L ∘ a := (funext m).symm
  obtain ⟨H, n, -, e⟩ := h
  refine ⟨(optionEquivLeft ℤ τ H).map (aeval a : _ →ₐ[ℤ] K).toRingHom, fun z => lead i n ?_, ?_⟩
  · rw [← w468006, map_eq_zero]
    exact (Polynomial.coeff_map _ _).symm.trans (by rw [z]; rfl)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← e, ← w788286]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext (w468006 _ a))
def w507647 (q N : ℕ) : Fin (N + 1) → Option (Fin q ⊕ Fin N) := Fin.cons none fun p => some (.inr p)
theorem v616128 {s q : ℕ} {c : Option (Fin q ⊕ Fin N) → L} {b : Fin s → L} (i : AlgebraicIndependent ℚ c)
    (a : ∀ l, w854558 g (c ∘ fun t => some (.inl t)) (b l)) (u : w213904 (N + 1) d → Fin s) {μ : w213904 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (z : eval (c ∘ w507647 q N) (v504839 (b ∘ u)) = 0) : b (u μ) = 0 := by
  have m : ∀ l, b l ∈ algebraicClosure (adjoin ℚ (c '' Set.range fun t => some (.inl t))) L := fun l => mem_algebraicClosure_iff.2
    (w053979 (i.comp _ fun _ _ e => by simpa using e) (a l) fun t => ⟨⟨_, subset_adjoin _ _ ⟨_, ⟨t, rfl⟩, rfl⟩⟩, rfl⟩)
  have := algebraicIndependent_iff.1 (w287967 i (Set.range fun t => some (.inl t)) (f := w507647 q N) (Fin.cons_injective_iff.2 ⟨by simp, fun _ _ e => by
    simpa using e⟩) (Fin.cases (by simp [w507647]) (by simp [w507647]))) (v504839 fun m' => ⟨b (u m'), m _⟩) ((w297641 _ _).trans z)
  have o := w257437 (fun m' => (⟨b (u m'), m _⟩ : algebraicClosure _ L)) e
  rw [this] at o
  simpa using congrArg Subtype.val o.symm
theorem v115716 {s q : ℕ} {β : Fin s → L} {S : Fin q → Fin s} (f : B.w889322 g (β ∘ S) β) (u : w213904 (N + 1) d → Fin s) {μ : w213904 (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (o : β (u μ) = 1) {w : Fin (N + 1) → L} (z : eval w (v504839 (β ∘ u)) = 0) (h : N ≤ g) (h' : d ≤ g) :
    w854558 (T 11 g) (Sum.elim (β ∘ S) fun p : Fin N => w p.succ) (w 0) := by
  refine w979580 ?_ (w560616 5 5 (C.w125260 (a := T 5 g) (.add (j := 0) (.v570375 le_rfl) .v952775)))
  choose H H0 w448691 w891873 using f.2.2
  have c := f.2.1
  have t := w433651 5 g
  have t' : 65536 ≤ T 5 g := w896229 5 g
  have ub := w579304 (τ := Option (Fin q ⊕ Fin N) ⊕ Fin s) (.inr ∘ u) (.inl ∘ w507647 q N) h h'
  generalize T 5 g = G at t t' ub
  let ρ : Fin s → Option (Fin q) → Option (Fin q ⊕ Fin N) ⊕ Fin s := fun l o => o.elim (.inr l) fun t => .inl (some (.inl t))
  have k : ∀ (A : Type) [Field A] (c : Option (Fin q ⊕ Fin N) → A) (b : Fin s → A) l, aeval (Sum.elim c b) (rename (ρ l) (H l)) =
      aeval (fun o : Option (Fin q) => o.elim (b l) (c ∘ fun t => some (.inl t))) (H l) :=
    fun _ _ _ _ l => (aeval_rename _ _ _).trans (congrArg (aeval · (H l)) (funext (by rintro (_ | _) <;> rfl)))
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y : Option (Option (Fin s)) → MvPolynomial (Option (Fin q ⊕ Fin N) ⊕ Fin s) ℤ, Y none = X (.inr (u μ)) - 1 ∧
      Y (some none) = up (.inr ∘ u) (.inl ∘ w507647 q N) ∧ ∀ l, Y (some (some l)) = rename (ρ l) (H l) :=
    w237472 _ _ _
  obtain ⟨m, m0, w841755, w470490⟩ := B.rel _ _ _ G G Y (by omega) (by
      rintro (_ | _ | l)
      exacts [w223984 ▸ w236634 (w053666 (w034423 _) w747348) (by omega), y2 ▸ ub, w501625 l ▸ w236634 (w925887 (w448691 l) _) t]) (by
      rintro Ω _ _ c ⟨b, r⟩ i
      have := v616128 i (fun l => ⟨H l, H0 l, w448691 l, by rw [← k, ← w501625]; exact r _⟩) u e ((w471978 (Sum.elim c b) (.inr ∘ u) (.inl ∘ w507647 q N)).symm.trans (y2 ▸ r _))
      simpa [w223984, this] using r none)
  refine ⟨m, m0, w841755, w470490 L _ ⟨β, ?_⟩⟩
  rintro (_ | _ | l)
  · simp [w223984, o]
  · rw [y2, w471978]
    exact Eq.trans (congrArg (eval · _) (funext (Fin.cases rfl fun _ => rfl))) z
  · rw [w501625, k]; exact w891873 l

end
end w438756.M.P
